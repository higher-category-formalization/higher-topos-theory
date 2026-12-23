module

import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.ContravariantSimplicialModel
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.FiberwiseEquivalences
import HigherToposTheory.Chapter6.LTop
import HigherToposTheory.Chapter6.LargeSpaceSheaves
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter6.ToposRepresentability
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Moving example: `LTop`/`RTop`, large space sheaves, and topos representability

On the presheaf ∞-topos `P = P(Fin 3)` of space-valued presheaves on three discrete points:

1. **HTT Definition 6.3.1.5 (`LTop`, `RTop`)**: `P` is a vertex of the subcomplexes `LTop.{0}` and
   `RTop.{0}` of `largeCatInfinity.{0}`, and the two non-commuting geometric automorphisms induced
   by `(0 1)` and `(1 2)` give distinct edges of `LTop.{0}` (inverse images) and of `RTop.{0}`
   (pushforwards), via `mem_LTop_vertex_iff`, `mem_RTop_vertex_iff`, `mem_LTop_edgeEquiv_symm_iff`
   and `mem_RTop_edgeEquiv_symm_iff`, with distinct actions on a non-constant presheaf `probe`
   (`0 ↦ Fin 0`, `1 ↦ Fin 1`, `2 ↦ Fin 2`).
2. **Universe lift & HTT Notation 6.3.5.16 (`SpacesUniverseEmbedding`, `LargeSpaceSheaves`)**:
   the representable large-space sheaf `F : Pᵒᵖ ⟶ largeSpaces.{0}` of `probe` preserves all
   small limits (hence defines a vertex of `largeSpaceSheaves.{0} P`), has essentially `0`-small
   values at every vertex of `P`, and is genuinely non-constant: at the Yoneda images `j(0)` and
   `j(1)` there is no morphism `F(j(1)) ⟶ F(j(0))` in `Ho(largeSpaces.{0})`, so `F(j(0))` and
   `F(j(1))` are not isomorphic.
3. **Topos representability (HTT Prop 5.5.2.2 / Steps 2–3 of Lemma 6.3.5.25)**:
   `exists_smallSpaceSheafFactorization_of_essentiallySmall` factors `F` through a small-space
   sheaf `F₀ : Pᵒᵖ ⟶ spaces.{0}`, and `exists_representingObject_largeSpaceSheaf_of_essentiallySmall`
   recovers a representing object `U ∈ P` directly from the ∞-topos structure on `P`.
4. **Pullback stability & pointwise equivalences (`FiberwiseEquivalences`)**:
   the non-trivial inverse image `swap01.inverseImage` preserves pullback squares in `P`, and
   equivalences in `largeSpaceSheaves.{0} P` are detected pointwise in `largeSpaces.{0}`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (leftFibrations leftMappingSpace
    leftMappingSpaceToCylinderFiber rightMappingSpaceToCylinderFiber
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
    exists_edge_of_homotopyCategory_hom
    oppositeJoinHom oppositeJoinHom_isIso
    uliftStdIso uliftJoinIso uliftJoinIso_inl uliftJoinIso_inr uliftJoinIso_naturality
    fullyFaithfulSSetULift
    kanComplex_ulift_iff quasicategory_ulift_iff)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe v

namespace HigherToposTheory.Examples.LargeSpaceSheavesRepresentability

noncomputable section

/-! ### Presheaf ∞-topos `P(Fin 3)` and non-commuting geometric automorphisms -/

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

private abbrev swap01 : GeometricMorphism.{0, 1} P P := permute (Equiv.swap 0 1)
private abbrev swap12 : GeometricMorphism.{0, 1} P P := permute (Equiv.swap 1 2)

private def spaceAt (i : Fin 3) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin i.val)))

private def probeDiagram : LiftedIndex ⟶ spaces.{0} where
  app n := ↾fun i ↦ (SSet.const (X := LiftedIndex) (spaceAt i.down)).app n i
  naturality m n φ := by
    ext i
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := LiftedIndex) (spaceAt i.down)).naturality φ) i

private def probe : P _⦋0⦌ := functionSpaceVertexEquiv LiftedIndex spaces probeDiagram

private def value (i : Fin 3) (x : P _⦋0⦌) : spaces.{0} _⦋0⦌ :=
  ((functionSpaceVertexEquiv LiftedIndex spaces).symm x).app (op ⦋0⦌) (ULift.up i)

private theorem value_probe (i : Fin 3) : value i probe = spaceAt i := by
  dsimp only [value, probe]
  rw [Equiv.symm_apply_apply]
  rfl

private theorem value_reindex_hom (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (x : P _⦋0⦌) :
    value i (((reindex σ).hom).app (op ⦋0⦌) x) = value (σ i) x := by
  dsimp only [value, reindex]
  have h := functionSpaceVertexEquiv_pre (indexIso σ).hom
    ((functionSpaceVertexEquiv LiftedIndex spaces).symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Equiv.symm_apply_apply]
  rfl

private theorem value_reindex_inv (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (x : P _⦋0⦌) :
    value i (((reindex σ).inv).app (op ⦋0⦌) x) = value (σ.symm i) x := by
  dsimp only [value, reindex]
  have h := functionSpaceVertexEquiv_pre (indexIso σ).inv
    ((functionSpaceVertexEquiv LiftedIndex spaces).symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Equiv.symm_apply_apply]
  rfl

private theorem spaceAt_injective : Function.Injective spaceAt := by
  intro i j h
  apply Fin.ext
  simpa [spaceAt, spaces.vertexEquiv_ofKan] using
    congrArg (fun x ↦ Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h

private theorem swap_inverseImage_eq (σ : Equiv.Perm (Fin 3)) :
    (permute σ).inverseImage = (reindex σ).inv := rfl

private theorem swap_pushforward_eq (σ : Equiv.Perm (Fin 3)) :
    (permute σ).pushforward = (reindex σ).hom := rfl

/-! ### Non-existence of morphisms `spaceAt 1 ⟶ spaceAt 0` in `Ho(spaces.{0})` -/

private theorem no_hom_spaceAt_one_zero :
    IsEmpty (SSet.HomotopyCategory.mk (spaceAt 1) ⟶ SSet.HomotopyCategory.mk (spaceAt 0)) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (X := spaces.{0}) h
  have hf : (spaces.vertexEquiv (spaceAt 1)).obj _⦋0⦌ →
      (spaces.vertexEquiv (spaceAt 0)).obj _⦋0⦌ :=
    (spacesHom e).hom.app (op ⦋0⦌)
  have h1 : (spaces.vertexEquiv (spaceAt 1)).obj _⦋0⦌ = Fin 1 := by
    simp [spaceAt, spaces.vertexEquiv_ofKan]
  have h0 : (spaces.vertexEquiv (spaceAt 0)).obj _⦋0⦌ = Fin 0 := by
    simp [spaceAt, spaces.vertexEquiv_ofKan]
  exact Fin.elim0 (h0 ▸ hf (h1 ▸ (0 : Fin 1)))

private theorem iso_of_areHomotopic_at {A B : SSet.{2}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (a : A _⦋0⦌) :
    Nonempty (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
      SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) a)) := by
  obtain ⟨e⟩ := h
  refine ⟨(eqToIso ?_).symm.trans
    (((SSet.mapHomotopyCategory (evalAtVertex a B)).mapIso e).trans (eqToIso ?_))⟩
  · exact congrArg SSet.HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv f a)
  · exact congrArg SSet.HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv g a)

private def mapHomotopyCategory_preimage_hom {A B : SSet.{2}} {f : A ⟶ B}
    (hFF : (SSet.mapHomotopyCategory f).FullyFaithful) {a b : A _⦋0⦌}
    (h : SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) a) ⟶
      SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) b)) :
    SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b :=
  hFF.preimage h

private theorem exists_down_hom_of_ulift_hom {A : SSet.{1}} [A.Quasicategory] {a b : A _⦋0⦌}
    (h : SSet.HomotopyCategory.mk (X := (SSet.uliftFunctor.{2, 1}).obj A) (ULift.up a) ⟶
      SSet.HomotopyCategory.mk (X := (SSet.uliftFunctor.{2, 1}).obj A) (ULift.up b)) :
    Nonempty (SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b) := by
  let : ((SSet.uliftFunctor.{2, 1}).obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom h
  exact ⟨SSet.HomotopyCategory.homMk
    ⟨e.edge.down, congrArg ULift.down e.src_eq, congrArg ULift.down e.tgt_eq⟩⟩

private theorem no_hom_liftedSpaceAt_one_zero :
    IsEmpty (SSet.HomotopyCategory.mk
        (spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (spaceAt 1))) ⟶
      SSet.HomotopyCategory.mk
        (spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (spaceAt 0)))) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨hFF⟩ := isFullyFaithful_spacesValueUniverseLift.{0}.ordinary
  obtain ⟨h0⟩ := exists_down_hom_of_ulift_hom (mapHomotopyCategory_preimage_hom hFF h)
  exact no_hom_spaceAt_one_zero.false h0

/-! ### Non-constant representable large-space sheaf `F = Hom_P(-, probe)` -/

private def uliftOp (X : SSet.{1}) :
    (SSet.uliftFunctor.{2, 1}).obj X.op ≅ ((SSet.uliftFunctor.{2, 1}).obj X).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

private def probeLargeSheaf : ((SSet.uliftFunctor.{2, 1}).obj P).op ⟶ largeSpaces.{0} :=
  (uliftOp P).inv ≫ printedCovariantYonedaRestriction (SSet.opObjEquiv.symm probe)

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallLimits_probeLargeSheaf :
    PreservesSmallLimits.{0, 2} probeLargeSheaf := by
  let : P.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{2, 1}).obj P).op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{2, 1}).obj P.op).Quasicategory :=
    (quasicategory_ulift_iff P.op).2 inferInstance
  intro K _ q hq
  have h1 : IsLimitDiagram (q ≫ (uliftOp P).inv) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (uliftOp P).inv) q).2 hq
  rw [probeLargeSheaf, ← Category.assoc]
  exact isLimitDiagram_comp_printedCovariantYonedaRestriction (SSet.opObjEquiv.symm probe)
    (q ≫ (uliftOp P).inv) h1

private def yonedaObj (i : Fin 3) : P _⦋0⦌ :=
  SSet.opObjEquiv ((printedOppositeYonedaEmbedding Index).app (op ⦋0⦌) (ULift.up i))

/-- `probeLargeSheaf` is genuinely non-constant on `P`: there is no morphism in
`Ho(largeSpaces.{0})` from its value at `yonedaObj 1` to its value at `yonedaObj 0`, so its
values at `yonedaObj 0` and `yonedaObj 1` are not isomorphic. -/
private theorem no_hom_probeLargeSheaf_yoneda_one_zero :
    IsEmpty
      (SSet.HomotopyCategory.mk
          (probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up (yonedaObj 1)))) ⟶
        SSet.HomotopyCategory.mk
          (probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up (yonedaObj 0))))) := by
  have hRep := areHomotopic_printedOppositeYonedaRepresentedDiagram Index probeDiagram
  obtain ⟨e1⟩ := iso_of_areHomotopic_at hRep (ULift.up (ULift.up (1 : Fin 3)))
  obtain ⟨e0⟩ := iso_of_areHomotopic_at hRep (ULift.up (ULift.up (0 : Fin 3)))
  refine ⟨fun h ↦ ?_⟩
  have hval (i : Fin 3) :
      probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up (yonedaObj i))) =
        (printedOppositeYonedaRepresentedDiagram Index probeDiagram).app (op ⦋0⦌)
          (ULift.up (ULift.up i)) := by
    dsimp only [probeLargeSheaf, uliftOp]
    rw [NatTrans.comp_app_apply]
    change (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm probe)).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm (yonedaObj i))) = _
    simp only [yonedaObj, Equiv.symm_apply_apply]
    rfl
  have hvalR (i : Fin 3) :
      ((SSet.uliftFunctor.{2, 1}).map probeDiagram ≫ spacesValueUniverseLift.{0}).app (op ⦋0⦌)
          (ULift.up (ULift.up i)) =
        spacesValueUniverseLift.{0}.app (op ⦋0⦌) (ULift.up (spaceAt i)) := rfl
  rw [hval 1, hval 0] at h
  rw [hvalR 1] at e1
  rw [hvalR 0] at e0
  exact no_hom_liftedSpaceAt_one_zero.false (e1.inv ≫ h ≫ e0.hom)

/-! ### Essential `0`-smallness of `probeLargeSheaf` at every vertex of `P` -/

private theorem isEssentiallySmallSpace_leftMappingSpace_iff_sharedRightMappingSpace
    {C : SSet.{v}} [C.Quasicategory] (a b : C _⦋0⦌) :
    IsEssentiallySmallSpace.{0} (leftMappingSpace a b) ↔
      IsEssentiallySmallSpace.{0} (LeanFormalizations.Quasicategories.rightMappingSpace a b) := by
  have hL := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a b)
  have hR := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b)
  constructor
  · intro h
    obtain ⟨K, hs, hk, g, hg⟩ := h
    obtain ⟨r, hr1, hr2⟩ := hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b
    exact ⟨K, hs, hk, g ≫ leftMappingSpaceToCylinderFiber a b ≫ r,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hL
          (simplicialGeometricWeakEquivalences_of_homotopyInverse
            ⟨rightMappingSpaceToCylinderFiber a b, hr2, hr1⟩))⟩
  · intro h
    obtain ⟨K, hs, hk, g, hg⟩ := h
    obtain ⟨l, hl1, hl2⟩ := hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a b
    exact ⟨K, hs, hk, g ≫ rightMappingSpaceToCylinderFiber a b ≫ l,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hR
          (simplicialGeometricWeakEquivalences_of_homotopyInverse
            ⟨leftMappingSpaceToCylinderFiber a b, hl2, hl1⟩))⟩

private theorem isEssentiallySmallSpace_leftMappingSpace_iff_rightMappingSpace
    {C : SSet.{v}} [C.Quasicategory] (a b : C _⦋0⦌) :
    IsEssentiallySmallSpace.{0} (leftMappingSpace a b) ↔
      IsEssentiallySmallSpace.{0} (HigherToposTheory.rightMappingSpace a b) := by
  rw [isEssentiallySmallSpace_leftMappingSpace_iff_sharedRightMappingSpace]
  let e := rightMappingSpaceIso a b
  constructor
  · intro ⟨K, hs, hk, g, hg⟩
    exact ⟨K, hs, hk, g ≫ e.inv, simplicialGeometricWeakEquivalences.comp_mem _ _ hg
      (simplicialGeometricWeakEquivalences.of_isIso e.inv)⟩
  · intro ⟨K, hs, hk, g, hg⟩
    exact ⟨K, hs, hk, g ≫ e.hom, simplicialGeometricWeakEquivalences.comp_mem _ _ hg
      (simplicialGeometricWeakEquivalences.of_isIso e.hom)⟩

private def ihomPointIso (X : SSet.{v}) : (ihom (Δ[0] : SSet.{v})).obj X ≅ X where
  hom := evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X
  inv := curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{v}) X)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev,
      CartesianMonoidalCategory.whiskerLeft_snd]
    have hcomp := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0)
      (𝟙 ((ihom (Δ[0] : SSet.{v})).obj X))
    rw [Category.id_comp, uncurry_id_eq_ev] at hcomp
    rw [hcomp, ← Category.assoc]
    have hsec : CartesianMonoidalCategory.snd (Δ[0] : SSet.{v}) ((ihom Δ[0]).obj X) ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 ((ihom Δ[0]).obj X)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hsec, Category.id_comp]
  inv_hom_id := by
    rw [comp_evalAtVertex, uncurry_curry]
    simp

private theorem isEssentiallySmallSpace_spacesVertex_of_leftMappingSpace
    (z : spaces.{1} _⦋0⦌)
    (h : IsEssentiallySmallSpace.{0}
      (leftMappingSpace (spaces.ofKan onePointSpace.{1}) z)) :
    IsEssentiallySmallSpace.{0} (spaces.vertexEquiv z).obj := by
  let L := SSet.uliftFunctor.{2, 1}
  rw [isEssentiallySmallSpace_leftMappingSpace_iff_rightMappingSpace] at h
  let Z := spaces.vertexEquiv z
  have hz : spaces.ofKan Z = z := spaces.ofKan_vertexEquiv z
  rw [← hz] at h
  obtain ⟨r, hr1, hr2⟩ := spacesInternalHomToRightMapping_homotopyInverse onePointSpace.{1} Z
  have hrWE : simplicialGeometricWeakEquivalences r :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ⟨spacesInternalHomToRightMapping onePointSpace.{1} Z, hr2, hr1⟩
  let eTerm : onePointSpace.{1}.obj ≅ (Δ[0] : SSet.{1}) :=
    IsTerminal.uniqueUpToIso
      (IsTerminal.ofUniqueHom
        (fun X ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl })
        (fun X f ↦ by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro _; rfl))
      stdSimplex.isTerminalObj₀
  let ePre : (ihom onePointSpace.{1}.obj).obj Z.obj ≅ (ihom (Δ[0] : SSet.{1})).obj Z.obj :=
    { hom := (pre eTerm.inv).app Z.obj
      inv := (pre eTerm.hom).app Z.obj
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app] }
  let e2 : L.obj ((ihom onePointSpace.{1}.obj).obj Z.obj) ≅ L.obj Z.obj :=
    L.mapIso (ePre ≪≫ ihomPointIso Z.obj)
  obtain ⟨K, hs, hk, g, hg⟩ := h
  have hs1 : FunctorToTypes.Small.{1} K := fun d ↦ by
    let := hs d
    exact ⟨ULift.{1, 0} (Shrink.{0} (K.obj d)), ⟨(equivShrink.{0} (K.obj d)).trans Equiv.ulift.symm⟩⟩
  let K' : SSet.{1} := FunctorToTypes.shrink.{1} K
  have hK'Small : FunctorToTypes.Small.{0} K' := fun d ↦ by
    let := hs d
    exact small_of_injective (equivShrink.{1} (K.obj d)).symm.injective
  let eK : L.obj K' ≅ K := IndAmbient.shrinkLiftIso.{1, 2} K
  let : K'.KanComplex := (kanComplex_ulift_iff K').1 (kanComplex_of_iso eK.hom)
  let g' : K' ⟶ Z.obj := fullyFaithfulSSetULift.preimage (eK.hom ≫ g ≫ r ≫ e2.hom)
  have hg' : simplicialGeometricWeakEquivalences g' := by
    rw [← simplicialGeometricWeakEquivalences_ulift_iff.{1, 2}]
    rw [fullyFaithfulSSetULift.map_preimage]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso eK.hom)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hrWE
          (simplicialGeometricWeakEquivalences.of_isIso e2.hom)))
  exact ⟨K', hK'Small, inferInstance, g', hg'⟩

private theorem yonedaEquiv_symm_map_apply {Z : SSet.{v}} {d e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (z : Z.obj d) :
    SSet.yonedaEquiv.symm (Z.map f z) = stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm z := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hnat := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm z).naturality f)
    (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop)))
  have h1 : (SSet.yonedaEquiv.symm z).app d (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop))) = z :=
    Equiv.apply_symm_apply SSet.yonedaEquiv z
  have h2 : (stdSimplex.obj d.unop).map f (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop))) =
      SSet.yonedaEquiv (stdSimplex.map f.unop) := by
    change ULift.up (f.unop ≫ 𝟙 d.unop) = ULift.up (𝟙 e.unop ≫ f.unop)
    simp
  rw [← h2]
  simpa only [CategoryTheory.types_comp_apply, h1] using hnat.symm

set_option backward.isDefEq.respectTransparency false in
private def uliftRightMappingSpaceIso {C : SSet.{1}} (x y : C _⦋0⦌) :
    (SSet.uliftFunctor.{2, 1}).obj (LeanFormalizations.Quasicategories.rightMappingSpace x y) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace
        (X := (SSet.uliftFunctor.{2, 1}).obj C) (ULift.up x) (ULift.up y) := by
  let L := SSet.uliftFunctor.{2, 1}
  let stdJoin (d : SimplexCategory) :
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[d.len] : SSet.{2}) Δ[0] ≅
        L.obj (LeanFormalizations.Quasicategories.simplicialJoin (Δ[d.len] : SSet.{1}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((uliftStdIso.{1, 2} d).symm.prod (uliftStdIso.{1, 2} ⦋0⦌).symm) ≪≫
      (uliftJoinIso.{1, 2} Δ[d.len] Δ[0]).symm
  have stdJoin_inl (d : SimplexCategory) :
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[d.len] : SSet.{2}) Δ[0] ≫
          (stdJoin d).hom =
        (uliftStdIso.{1, 2} d).inv ≫
          L.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[d.len] Δ[0]) := by
    dsimp only [stdJoin]
    rw [Iso.trans_hom, ← Category.assoc]
    change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[d.len] : SSet.{2}) Δ[0] ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{1, 2} d).inv ×ₘ (uliftStdIso.{1, 2} ⦋0⦌).inv)) ≫
        (uliftJoinIso.{1, 2} Δ[d.len] Δ[0]).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, uliftJoinIso_inl]
  have stdJoin_inr (d : SimplexCategory) :
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[d.len] : SSet.{2}) Δ[0] ≫
          (stdJoin d).hom =
        (uliftStdIso.{1, 2} ⦋0⦌).inv ≫
          L.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[d.len] Δ[0]) := by
    dsimp only [stdJoin]
    rw [Iso.trans_hom, ← Category.assoc]
    change (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[d.len] : SSet.{2}) Δ[0] ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{1, 2} d).inv ×ₘ (uliftStdIso.{1, 2} ⦋0⦌).inv)) ≫
        (uliftJoinIso.{1, 2} Δ[d.len] Δ[0]).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, uliftJoinIso_inr]
  have stdJoin_nat {d e : SimplexCategory} (f : e ⟶ d) :
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫
          (stdJoin d).hom =
        (stdJoin e).hom ≫
          L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.map f ×ₘ 𝟙 Δ[0])) := by
    dsimp only [stdJoin]
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
    have hstd : stdSimplex.map f ≫ (uliftStdIso.{1, 2} d).inv =
        (uliftStdIso.{1, 2} e).inv ≫ L.map (stdSimplex.map f) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro s; rfl
    have h1 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{1, 2} d).inv ×ₘ (uliftStdIso.{1, 2} ⦋0⦌).inv) =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{1, 2} e).inv ×ₘ (uliftStdIso.{1, 2} ⦋0⦌).inv) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (L.map (stdSimplex.map f) ×ₘ L.map (𝟙 Δ[0])) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
    change (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((uliftStdIso.{1, 2} d).inv ×ₘ (uliftStdIso.{1, 2} ⦋0⦌).inv)) ≫
        (uliftJoinIso.{1, 2} Δ[d.len] Δ[0]).inv = _
    rw [h1, Category.assoc, Category.assoc]
    congr 1
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (L.map (stdSimplex.map f) ×ₘ L.map (𝟙 Δ[0])) ≫
        (uliftJoinIso.{1, 2} Δ[d.len] Δ[0]).inv =
      (uliftJoinIso.{1, 2} Δ[e.len] Δ[0]).inv ≫
        L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map f ×ₘ 𝟙 Δ[0]))
    rw [Iso.comp_inv_eq, Category.assoc, uliftJoinIso_naturality, Iso.inv_hom_id_assoc]
  have hconst (d : SimplexCategory) (c : C _⦋0⦌) :
      (uliftStdIso.{1, 2} d).inv ≫ L.map (SSet.const c : (Δ[d.len] : SSet.{1}) ⟶ C) =
        SSet.const (ULift.up c) := by
    apply SSet.hom_ext; intro k; apply ConcreteCategory.hom_ext; intro s; rfl
  let eMid (d : SimplexCategoryᵒᵖ) :
      { φ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[d.unop.len] : SSet.{1}) Δ[0] ⟶ C //
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[d.unop.len] Δ[0] ≫ φ = SSet.const x ∧
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[d.unop.len] Δ[0] ≫ φ = SSet.const y } ≃
      { ψ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[d.unop.len] : SSet.{2}) Δ[0] ⟶ L.obj C //
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[d.unop.len] Δ[0] ≫ ψ = SSet.const (ULift.up x) ∧
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[d.unop.len] Δ[0] ≫ ψ = SSet.const (ULift.up y) } :=
    { toFun := fun ⟨φ, hl, hr⟩ ↦
        ⟨(stdJoin d.unop).hom ≫ L.map φ,
          by rw [← Category.assoc, stdJoin_inl, Category.assoc, ← L.map_comp, hl, hconst],
          by rw [← Category.assoc, stdJoin_inr, Category.assoc, ← L.map_comp, hr, hconst]⟩
      invFun := fun ⟨ψ, hl, hr⟩ ↦
        ⟨fullyFaithfulSSetULift.preimage ((stdJoin d.unop).inv ≫ ψ),
          fullyFaithfulSSetULift.map_injective (by
            rw [L.map_comp, fullyFaithfulSSetULift.map_preimage, ← Category.assoc]
            have h' : L.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[d.unop.len] Δ[0]) ≫
                (stdJoin d.unop).inv =
                (uliftStdIso.{1, 2} d.unop).hom ≫
                  LeanFormalizations.Quasicategories.simplicialJoinInl Δ[d.unop.len] Δ[0] := by
              rw [Iso.comp_inv_eq, Category.assoc, stdJoin_inl, Iso.hom_inv_id_assoc]
            rw [h', Category.assoc, hl, ← hconst, Iso.hom_inv_id_assoc]),
          fullyFaithfulSSetULift.map_injective (by
            rw [L.map_comp, fullyFaithfulSSetULift.map_preimage, ← Category.assoc]
            have h' : L.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[d.unop.len] Δ[0]) ≫
                (stdJoin d.unop).inv =
                (uliftStdIso.{1, 2} ⦋0⦌).hom ≫
                  LeanFormalizations.Quasicategories.simplicialJoinInr Δ[d.unop.len] Δ[0] := by
              rw [Iso.comp_inv_eq, Category.assoc, stdJoin_inr, Iso.hom_inv_id_assoc]
            rw [h', Category.assoc, hr, ← hconst, Iso.hom_inv_id_assoc])⟩
      left_inv := fun ⟨φ, _, _⟩ ↦ Subtype.ext (fullyFaithfulSSetULift.map_injective (by
        dsimp only
        rw [fullyFaithfulSSetULift.map_preimage, Iso.inv_hom_id_assoc]))
      right_inv := fun ⟨ψ, _, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [fullyFaithfulSSetULift.map_preimage, Iso.hom_inv_id_assoc]) }
  let φ (k : SimplexCategoryᵒᵖ) :=
    Equiv.ulift.trans
      ((SSet.yonedaEquiv.symm.trans
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (stdSimplex.obj k.unop) x y)).trans
        ((eMid k).trans
          ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
              (X := L.obj C) (stdSimplex.obj k.unop) (ULift.up x) (ULift.up y)).symm.trans
            SSet.yonedaEquiv)))
  have hφ (k : SimplexCategoryᵒᵖ)
      (t : (L.obj (LeanFormalizations.Quasicategories.rightMappingSpace x y)).obj k) :
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
        (X := L.obj C) (stdSimplex.obj k.unop) (ULift.up x) (ULift.up y)
        (SSet.yonedaEquiv.symm (φ k t))).val =
        (stdJoin k.unop).hom ≫
          L.map (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            (stdSimplex.obj k.unop) x y (SSet.yonedaEquiv.symm t.down)).val := by
    dsimp only [φ, Equiv.trans_apply, Equiv.ulift_apply]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  refine NatIso.ofComponents (fun k ↦ (φ k).toIso) (fun {d e} f ↦ ?_)
  · apply ConcreteCategory.hom_ext
    intro s
    apply SSet.yonedaEquiv.symm.injective
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
      (X := L.obj C) (stdSimplex.obj e.unop) (ULift.up x) (ULift.up y)).injective
    apply Subtype.ext
    change (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
        (X := L.obj C) (stdSimplex.obj e.unop) (ULift.up x) (ULift.up y)
        (SSet.yonedaEquiv.symm (φ e
          ((L.obj (LeanFormalizations.Quasicategories.rightMappingSpace x y)).map f s)))).val =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
        (X := L.obj C) (stdSimplex.obj e.unop) (ULift.up x) (ULift.up y)
        (SSet.yonedaEquiv.symm
          ((LeanFormalizations.Quasicategories.rightMappingSpace
            (X := L.obj C) (ULift.up x) (ULift.up y)).map f (φ d s)))).val
    rw [hφ e, yonedaEquiv_symm_map_apply,
      LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality]
    dsimp only
    rw [hφ d]
    change (stdJoin e.unop).hom ≫
        L.map (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
          (stdSimplex.obj e.unop) x y
          (SSet.yonedaEquiv.symm
            ((LeanFormalizations.Quasicategories.rightMappingSpace x y).map f s.down))).val = _
    rw [yonedaEquiv_symm_map_apply,
      LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality,
      L.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (stdJoin_nat f.unop).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isEssentiallySmallSpace_probeLargeSheaf (x : P _⦋0⦌) :
    IsEssentiallySmallSpace.{0}
      (spaces.vertexEquiv
        (probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up x)))).obj := by
  let L := SSet.uliftFunctor.{2, 1}
  let yP : P.op _⦋0⦌ := SSet.opObjEquiv.symm probe
  let xP : P.op _⦋0⦌ := SSet.opObjEquiv.symm x
  have hval : probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up x)) =
      (printedCovariantYonedaRestriction yP).app (op ⦋0⦌) (ULift.up xP) := by
    dsimp only [probeLargeSheaf, uliftOp]
    rw [NatTrans.comp_app_apply]
    rfl
  rw [hval]
  apply isEssentiallySmallSpace_spacesVertex_of_leftMappingSpace
  let : P.op.Quasicategory := quasicategory_op
  let : (L.obj P.op).Quasicategory := (quasicategory_ulift_iff P.op).2 inferInstance
  have hzig := printedCovariantYonedaRestriction_pointUnder_zigzag yP
  have hLF1 : leftFibrations (pullback.snd pointedSpacesProjection.{1}
      (printedCovariantYonedaRestriction yP)) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  have hLF2 : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (ULift.up yP) : (Δ[0] : SSet.{2}) ⟶ L.obj P.op)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  obtain ⟨v, hv⟩ := exists_covariantHEquivalence_of_zigzag hLF2 (Relation.EqvGen.symm _ _ hzig)
  have hfib := (covariantHEquivalences_iff_geometric_vertexFibres v hLF2 hLF1).1 hv
    (SSet.const (ULift.up xP))
  let z := (printedCovariantYonedaRestriction yP).app (op ⦋0⦌) (ULift.up xP)
  have hcomp : (SSet.const (ULift.up xP) : (Δ[0] : SSet.{2}) ⟶ L.obj P.op) ≫
      printedCovariantYonedaRestriction yP = SSet.const z := SSet.const_comp _ _
  let eTarget1 : pullback (pullback.snd pointedSpacesProjection.{1}
      (printedCovariantYonedaRestriction yP)) (SSet.const (ULift.up xP)) ≅
      pullback pointedSpacesProjection.{1} (SSet.const z) :=
    (pullbackLeftPullbackSndIso pointedSpacesProjection.{1}
      (printedCovariantYonedaRestriction yP) (SSet.const (ULift.up xP))) ≪≫
    eqToIso (congrArg (fun g ↦ pullback pointedSpacesProjection.{1} g) hcomp)
  have hpt : onePointSpaceVertex.{1} = SSet.const (spaces.ofKan onePointSpace.{1}) := by
    apply SSet.yonedaEquiv.injective
    apply spaces.vertexEquiv.injective
    rw [SSet.yonedaEquiv_const, spaces.vertexEquiv_ofKan]
    rfl
  let eTarget : pullback (pullback.snd pointedSpacesProjection.{1}
      (printedCovariantYonedaRestriction yP)) (SSet.const (ULift.up xP)) ≅
      leftMappingSpace (spaces.ofKan onePointSpace.{1}) z :=
    eTarget1 ≪≫ eqToIso (by rw [pointedSpacesProjection, hpt]) ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace (spaces.ofKan onePointSpace.{1}) z
  have hSrcSmall : IsEssentiallySmallSpace.{0}
      (leftMappingSpace (X := L.obj P.op) (ULift.up yP) (ULift.up xP)) := by
    let : (L.obj P.op).Quasicategory := (quasicategory_ulift_iff P.op).2 inferInstance
    rw [isEssentiallySmallSpace_leftMappingSpace_iff_sharedRightMappingSpace]
    have hPop : IsEssentiallySmallSpace.{0}
        (LeanFormalizations.Quasicategories.rightMappingSpace yP xP) := by
      have hP : IsEssentiallySmallSpace.{0} (leftMappingSpace x probe) :=
        (isEssentiallySmallSpace_leftMappingSpace_iff_rightMappingSpace x probe).2
          (locallySmall_printedPresheaves Index x probe)
      obtain ⟨K, hs, hk, g, hg⟩ := hP
      let : IsIso (oppositeJoinHom x probe) := oppositeJoinHom_isIso x probe
      exact ⟨K.op, fun d ↦ hs (op d.unop), inferInstance,
        SSet.opFunctor.map g ≫ oppositeJoinHom x probe,
        simplicialGeometricWeakEquivalences.comp_mem _ _
          ((simplicialGeometricWeakEquivalences_opFunctor_map_iff g).2 hg)
          (simplicialGeometricWeakEquivalences.of_isIso _)⟩
    obtain ⟨K, hs, hk, g, hg⟩ := hPop
    let eLift := uliftRightMappingSpaceIso yP xP
    exact ⟨L.obj K, fun d ↦ by
        let := hs d
        exact small_of_injective (ULift.down_injective (α := K.obj d)),
      (kanComplex_ulift_iff K).2 hk, L.map g ≫ eLift.hom,
      simplicialGeometricWeakEquivalences.comp_mem _ _
        ((simplicialGeometricWeakEquivalences_ulift_iff g).2 hg)
        (simplicialGeometricWeakEquivalences.of_isIso eLift.hom)⟩
  let eSrc : leftMappingSpace (X := L.obj P.op) (ULift.up yP) (ULift.up xP) ≅
      ((Over.pullback (SSet.const (ULift.up xP) : (Δ[0] : SSet.{2}) ⟶ L.obj P.op)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (ULift.up yP) : (Δ[0] : SSet.{2}) ⟶ L.obj P.op)))).left :=
    (simplicialUndercategoryPointFiberIsoLeftMappingSpace
      (C := L.obj P.op) (ULift.up yP) (ULift.up xP)).symm
  obtain ⟨K, hs, hk, g, hg⟩ := hSrcSmall
  let fFib := ((Over.pullback (SSet.const (ULift.up xP) : (Δ[0] : SSet.{2}) ⟶ L.obj P.op)).map v).left
  let eTgt : ((Over.pullback (SSet.const (ULift.up xP) : (Δ[0] : SSet.{2}) ⟶ L.obj P.op)).obj
      (Over.mk (pullback.snd pointedSpacesProjection.{1}
        (printedCovariantYonedaRestriction yP)))).left ≅
      leftMappingSpace (spaces.ofKan onePointSpace.{1}) z := eTarget
  exact ⟨K, hs, hk,
    g ≫ eSrc.hom ≫ fFib ≫ eTgt.hom,
    simplicialGeometricWeakEquivalences.comp_mem _ _ hg
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso eSrc.hom)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hfib
          (simplicialGeometricWeakEquivalences.of_isIso eTgt.hom)))⟩

/-! ### Moving witnesses exercising all new Chapter 6 modules -/

private def PTop : SmallQuasicategory.{1} := ⟨P, inferInstance⟩

private theorem permute_mem_LTopData_hom (σ : Equiv.Perm (Fin 3)) :
    LTopData.{0}.hom (X := PTop) (Y := PTop)
      presheafTopos presheafTopos (permute σ).inverseImage :=
  GeometricMorphism.mem_LTopData_hom (X := PTop) (Y := PTop) (permute σ)

private theorem permute_mem_RTopData_hom (σ : Equiv.Perm (Fin 3)) :
    RTopData.{0}.hom (X := PTop) (Y := PTop)
      presheafTopos presheafTopos (permute σ).pushforward :=
  GeometricMorphism.mem_RTopData_hom (X := PTop) (Y := PTop) (permute σ)

/-- The same inverse images are morphisms of `LTop` in the sense of `IsLTopMorphism`, via the
comparison `LTopData_hom_iff` behind `catInfinitySubcategory_LTopData_eq_LTop`. -/
example (σ : Equiv.Perm (Fin 3)) : IsLTopMorphism.{0} (permute σ).inverseImage :=
  (LTopData_hom_iff (X := PTop) (Y := PTop) presheafTopos presheafTopos _).1
    (permute_mem_LTopData_hom σ)

/-- The edge of `largeCatInfinity.{0}` from `P(Fin 3)` to itself classifying a functor `P ⟶ P`. -/
private abbrev edgeOf (f : P ⟶ P) : largeCatInfinity.{0} _⦋1⦌ :=
  SSet.yonedaEquiv ((catInfinity.edgeEquiv PTop PTop).symm f).val

private theorem edgeOf_injective : Function.Injective edgeOf := fun _ _ h ↦
  (catInfinity.edgeEquiv PTop PTop).symm.injective (Subtype.ext (SSet.yonedaEquiv.injective h))

private theorem vertex_mem_LTop : catInfinity.vertexEquiv.symm PTop ∈ LTop.{0}.obj (op ⦋0⦌) :=
  (mem_LTop_vertex_iff _).2 (by rw [Equiv.apply_symm_apply]; exact presheafTopos)

private theorem vertex_mem_RTop : catInfinity.vertexEquiv.symm PTop ∈ RTop.{0}.obj (op ⦋0⦌) :=
  (mem_RTop_vertex_iff _).2 (by rw [Equiv.apply_symm_apply]; exact presheafTopos)

/-- Witness 1 (HTT Definition 6.3.1.5): `P(Fin 3)` is a vertex of the subcomplexes `LTop.{0}` and
`RTop.{0}` of `largeCatInfinity.{0}`, and the transpositions `(0 1)` and `(1 2)` induce distinct
edges of `LTop.{0}` (inverse images) and of `RTop.{0}` (pushforwards), with non-trivial, distinct
actions on the non-constant presheaf `probe`. -/
example :
    catInfinity.vertexEquiv.symm PTop ∈ LTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm PTop ∈ RTop.{0}.obj (op ⦋0⦌) ∧
    edgeOf swap01.inverseImage ∈ LTop.{0}.obj (op ⦋1⦌) ∧
    edgeOf swap12.inverseImage ∈ LTop.{0}.obj (op ⦋1⦌) ∧
    edgeOf swap01.pushforward ∈ RTop.{0}.obj (op ⦋1⦌) ∧
    edgeOf swap12.pushforward ∈ RTop.{0}.obj (op ⦋1⦌) ∧
    edgeOf swap01.inverseImage ≠ edgeOf swap12.inverseImage ∧
    edgeOf swap01.pushforward ≠ edgeOf swap12.pushforward := by
  have hL (σ : Equiv.Perm (Fin 3)) : edgeOf (permute σ).inverseImage ∈ LTop.{0}.obj (op ⦋1⦌) :=
    (mem_LTop_edgeEquiv_symm_iff (X := PTop) (Y := PTop) presheafTopos presheafTopos _).2
      (permute_mem_LTopData_hom σ)
  have hR (σ : Equiv.Perm (Fin 3)) : edgeOf (permute σ).pushforward ∈ RTop.{0}.obj (op ⦋1⦌) :=
    (mem_RTop_edgeEquiv_symm_iff (X := PTop) (Y := PTop) presheafTopos presheafTopos _).2
      (permute_mem_RTopData_hom σ)
  refine ⟨vertex_mem_LTop, vertex_mem_RTop, hL (Equiv.swap 0 1), hL (Equiv.swap 1 2),
    hR (Equiv.swap 0 1), hR (Equiv.swap 1 2), fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := edgeOf_injective h
    have hv := congrArg (fun k : P ⟶ P ↦ value 0 (k.app (op ⦋0⦌) probe)) heq
    have h01 : value 0 (swap01.inverseImage.app (op ⦋0⦌) probe) = spaceAt 1 := by
      rw [swap_inverseImage_eq, value_reindex_inv, value_probe]
      exact congrArg spaceAt (by decide)
    have h12 : value 0 (swap12.inverseImage.app (op ⦋0⦌) probe) = spaceAt 0 := by
      rw [swap_inverseImage_eq, value_reindex_inv, value_probe]
      exact congrArg spaceAt (by decide)
    have hne : (1 : Fin 3) ≠ 0 := by decide
    exact hne (spaceAt_injective (h01.symm.trans (hv.trans h12)))
  · have heq := edgeOf_injective h
    have hv := congrArg (fun k : P ⟶ P ↦ value 0 (k.app (op ⦋0⦌) probe)) heq
    have h01 : value 0 (swap01.pushforward.app (op ⦋0⦌) probe) = spaceAt 1 := by
      rw [swap_pushforward_eq, value_reindex_hom, value_probe]
      exact congrArg spaceAt (by decide)
    have h12 : value 0 (swap12.pushforward.app (op ⦋0⦌) probe) = spaceAt 0 := by
      rw [swap_pushforward_eq, value_reindex_hom, value_probe]
      exact congrArg spaceAt (by decide)
    have hne : (1 : Fin 3) ≠ 0 := by decide
    exact hne (spaceAt_injective (h01.symm.trans (hv.trans h12)))

/-- Witness 2 (HTT Notation 6.3.5.16, Prop 5.5.2.2, and Steps 2–3 of Lemma 6.3.5.25):
the genuinely non-constant large-space sheaf `probeLargeSheaf` on `P(Fin 3)` belongs to
`largeSpaceSheaves.{0} P`, has non-isomorphic values at `yonedaObj 0` and `yonedaObj 1`, factors
through a small-space sheaf `F₀ ∈ smallSpaceSheaves.{0} P`, and is represented by an object
`U ∈ P(Fin 3)`. -/
example :
    (SSet.functionSpaceVertexEquiv _ _ probeLargeSheaf ∈
      (largeSpaceSheaves.{0} P).obj (op ⦋0⦌)) ∧
    IsEmpty
      (SSet.HomotopyCategory.mk
          (probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up (yonedaObj 0)))) ≅
        SSet.HomotopyCategory.mk
          (probeLargeSheaf.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up (yonedaObj 1))))) ∧
    (∃ F₀ : P.op ⟶ spaces.{0},
      PreservesSmallLimits.{0, 1} F₀ ∧
      AreHomotopic
        ((SSet.uliftFunctor.{2, 1}).map F₀ ≫ spacesValueUniverseLift.{0})
        probeLargeSheaf) ∧
    (∃ U : P _⦋0⦌,
      AreHomotopic ((uliftOpIso.{1, 2} P).hom ≫ probeLargeSheaf)
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U))) := by
  refine ⟨(mem_sheavesOn_vertex _ _ _).2 preservesSmallLimits_probeLargeSheaf,
    ⟨fun e ↦ no_hom_probeLargeSheaf_yoneda_one_zero.false e.inv⟩,
    exists_smallSpaceSheafFactorization_of_essentiallySmall probeLargeSheaf
      preservesSmallLimits_probeLargeSheaf isEssentiallySmallSpace_probeLargeSheaf,
    exists_representingObject_largeSpaceSheaf_of_essentiallySmall presheafTopos
      probeLargeSheaf preservesSmallLimits_probeLargeSheaf
      isEssentiallySmallSpace_probeLargeSheaf⟩

/-- Witness 3 (`FiberwiseEquivalences`): the non-trivial left-exact inverse image
`swap01.inverseImage` preserves pullback squares in `P`, and equivalences in
`largeSpaceSheaves.{0} P` are detected pointwise in `largeSpaces.{0}`. -/
example :
    (∀ (s : (Δ[1] ⊗ Δ[1] : SSet.{1}) ⟶ P),
      IsPullbackSquare s → IsPullbackSquare (s ≫ swap01.inverseImage)) ∧
    (∀ {F G : (largeSpaceSheaves.{0} P : SSet.{2}) _⦋0⦌} (e : SSet.Edge F G),
      IsIso (SSet.HomotopyCategory.homMk e) ↔
        ∀ x : P _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk
          (e.map (largeSpaceSheavesEvaluation.{0} P x)))) :=
  ⟨fun _ hs ↦ isPullbackSquare_comp_of_isLeftExact swap01.leftExact hs,
   fun e ↦ isIso_homMk_largeSpaceSheaves_iff e⟩

end

end HigherToposTheory.Examples.LargeSpaceSheavesRepresentability
