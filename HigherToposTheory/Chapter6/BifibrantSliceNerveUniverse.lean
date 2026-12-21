module

public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# The bifibrant slice comparison in the object universe

This extends HTT Lemma 6.1.3.13 to simplicial model categories whose objects,
ordinary morphisms and mapping simplices have independent universe levels.
The change of universe preserves the actual structure arrows and the strict
pullbacks defining the enrichment of the model slice.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v h

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{max u v}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{v, u}

private def liftUnitHom (X : V) : (𝟙_ V ⟶ X) ≃ (𝟙_ W ⟶ (L).obj X) :=
  fullyFaithfulSSetULift.{u,v}.homEquiv.trans
    ((Functor.Monoidal.εIso L).symm.homCongr (Iso.refl _))

private theorem liftUnitHom_apply (X : V) (f : 𝟙_ V ⟶ X) :
    liftUnitHom.{u,v} X f = Functor.LaxMonoidal.ε L ≫ (L).map f := by
  simp only [liftUnitHom, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, Functor.Monoidal.εIso_hom]

private theorem liftHasLiftingProperty {A B X Y : V} (i : A ⟶ B) (p : X ⟶ Y)
    [HasLiftingProperty i p] : HasLiftingProperty ((L).map i) ((L).map p) := by
  let ff := fullyFaithfulSSetULift.{u,v}
  refine ⟨fun {f g} sq ↦ ?_⟩
  have down : CommSq (ff.preimage f) i p (ff.preimage g) := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, sq.w]
  refine ⟨⟨(L).map down.lift, ?_, ?_⟩⟩
  · rw [← Functor.map_comp, down.fac_left, ff.map_preimage]
  · rw [← Functor.map_comp, down.fac_right, ff.map_preimage]

private theorem liftFibration {X Y : V} (p : X ⟶ Y) [Fibration p] :
    Fibration ((L).map p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B k hk
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hk
  obtain ⟨n, ⟨i⟩⟩ := hk
  let a := uliftHornIso.{u,v} (n + 1) i
  let b := uliftStdIso.{u,v} ⦋n + 1⦌
  let j := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk ((L).map j) ≅ Arrow.mk (SSet.horn.{max u v} (n + 1) i).ι :=
    Arrow.isoMk a b (uliftHornIso_ι (n + 1) i).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e _).1 (liftHasLiftingProperty j p)

private def liftBoundaryIso (n : ℕ) :
    (L).obj (boundary.{u} n : V) ≅ (boundary.{max u v} n : W) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem liftTrivialFibration {X Y : V} (p : X ⟶ Y)
    (h : (MorphismProperty.monomorphisms V).rlp p) : (MorphismProperty.monomorphisms W).rlp ((L).map p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let a := liftBoundaryIso.{u,v} n
  let b := uliftStdIso.{u,v} ⦋n⦌
  let j := (boundary.{u} n).ι
  let e : Arrow.mk ((L).map j) ≅ Arrow.mk (boundary.{max u v} n).ι :=
    Arrow.isoMk a b rfl
  let := h j (MorphismProperty.monomorphisms.infer_property _)
  exact (HasLiftingProperty.iff_of_arrow_iso_left e _).1 (liftHasLiftingProperty j p)

namespace HigherToposTheory.SimplicialTensorCotensor

section ModelComparison

variable {D : Type v} [Category.{h} D] [EnrichedOrdinaryCategory V D] [ModelCategory D]
  (T : SimplicialTensorCotensor (C := D))

private theorem mappingComparison_fibration (hT : T.IsModelCompatible)
    {a b x y : D} (i : a ⟶ b) (p : x ⟶ y) [hi : Cofibration i] [hp : Fibration p] :
    Fibration (mappingComparison.{u} i p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro K K' s hs
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hs
  obtain ⟨n, ⟨k⟩⟩ := hs
  let j := (SSet.horn.{u} (n + 1) k).ι
  have hj := hT.2 i j hi inferInstance (.inr (SSet.anodyneExtensions.horn_ι k))
  let : Cofibration (T.pushoutProduct i j) := (cofibration_iff _).2 hj.1
  let : WeakEquivalence (T.pushoutProduct i j) := (weakEquivalence_iff _).2 hj.2
  exact (T.hasLiftingProperty_mappingComparison i j p).1 inferInstance

private theorem mappingComparison_trivial (hT : T.IsModelCompatible)
    {a b x y : D} (i : a ⟶ b) (p : x ⟶ y) [hi : Cofibration i] [hp : Fibration p]
    (h : WeakEquivalence i ∨ WeakEquivalence p) :
    (MorphismProperty.monomorphisms V).rlp (mappingComparison.{u} i p) := by
  intro K K' j hj
  let : Mono j := hj
  apply (T.hasLiftingProperty_mappingComparison i j p).1
  rcases h with h | h
  · have h' := hT.2 i j hi inferInstance (.inl h)
    let : Cofibration (T.pushoutProduct i j) := (cofibration_iff _).2 h'.1
    let : WeakEquivalence (T.pushoutProduct i j) := (weakEquivalence_iff _).2 h'.2
    infer_instance
  · let : WeakEquivalence p := h
    let : Cofibration (T.pushoutProduct i j) := hT.1 i j hi inferInstance
    infer_instance

private def tensorInitialHom (b : D) : IsTerminal ((⊥_ D) ⟶[V] (show D from b)) := by
  have hI (K : V) : IsInitial ((T.tensor.obj (⊥_ D)).obj K) := by
    let : (T.tensor.flip.obj K).IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
    exact IsInitial.isInitialObj (T.tensor.flip.obj K) _ initialIsInitial
  exact IsTerminal.ofUniqueHom
    (fun K ↦ (T.tensorHom.adj (⊥_ D)).homEquiv K b ((hI K).to b))
    fun K g ↦ ((T.tensorHom.adj (⊥_ D)).homEquiv K b).symm.injective
      (by rw [Equiv.symm_apply_apply]; exact (hI K).hom_ext _ _)

end ModelComparison
end HigherToposTheory.SimplicialTensorCotensor

private local instance liftEnrichedOrdinary {D : Type (max u v)}
    [Category.{h} D] [EnrichedOrdinaryCategory V D] :
    EnrichedOrdinaryCategory W (TransportEnrichment L D) :=
  TransportEnrichment.enrichedOrdinaryCategory D L liftUnitHom liftUnitHom_apply

private local instance : PreservesFiniteLimits L := by
  unfold SSet.uliftFunctor
  infer_instance

section Whiskering

variable {D : Type (max u v)} [Category.{h} D] [EnrichedOrdinaryCategory V D]

private theorem liftedPoint {a b : TransportEnrichment L D} (p : a ⟶ b) :
    eHomEquiv W p = Functor.LaxMonoidal.ε L ≫ (L).map (eHomEquiv V (C := D) p) :=
  liftUnitHom_apply _ _

private theorem liftWhiskerLeft (a : TransportEnrichment L D)
    {x y : TransportEnrichment L D} (p : x ⟶ y) :
    eHomWhiskerLeft W a p = (L).map (eHomWhiskerLeft V (C := D) a p) := by
  let H := ((show D from a) ⟶[V] (show D from x))
  let X := ((show D from x) ⟶[V] (show D from y))
  let q := eHomEquiv V (C := D) p
  let m := eComp V (C := D) a x y
  simp only [eHomWhiskerLeft, liftedPoint, TransportEnrichment.eComp_eq,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.map_comp]
  change (ρ_ ((L).obj H)).inv ≫ (L).obj H ◁ Functor.LaxMonoidal.ε L ≫
      (L).obj H ◁ (L).map q ≫ Functor.LaxMonoidal.μ L H X ≫ (L).map m =
    (L).map (ρ_ H).inv ≫ (L).map (H ◁ q) ≫ (L).map m
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.right_unitality_inv_assoc]

private theorem liftWhiskerRight {a b : TransportEnrichment L D} (i : a ⟶ b)
    (x : TransportEnrichment L D) :
    eHomWhiskerRight W i x = (L).map (eHomWhiskerRight V (C := D) i x) := by
  let H := ((show D from b) ⟶[V] (show D from x))
  let X := ((show D from a) ⟶[V] (show D from b))
  let q := eHomEquiv V (C := D) i
  let m := eComp V (C := D) a b x
  simp only [eHomWhiskerRight, liftedPoint, TransportEnrichment.eComp_eq,
    MonoidalCategory.comp_whiskerRight, Category.assoc, Functor.map_comp]
  change (λ_ ((L).obj H)).inv ≫ Functor.LaxMonoidal.ε L ▷ (L).obj H ≫
      (L).map q ▷ (L).obj H ≫ Functor.LaxMonoidal.μ L X H ≫ (L).map m =
    (L).map (λ_ H).inv ≫ (L).map (q ▷ H) ≫ (L).map m
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

end Whiskering

namespace HigherToposTheory.BifibrantSliceNerve

attribute [local instance] uliftCategory

/-- Relabel objects by their universe lift while retaining the original enriched homs. -/
@[expose, instance_reducible] def liftObjectsEnrichment (D : Type v) [Category.{h} D]
    [EnrichedOrdinaryCategory V D] : EnrichedOrdinaryCategory V (ULift.{u} D) where
  Hom x y := x.down ⟶[V] y.down
  id x := eId V x.down
  comp x y z := eComp V x.down y.down z.down
  id_comp x y := EnrichedCategory.id_comp x.down y.down
  comp_id x y := EnrichedCategory.comp_id x.down y.down
  assoc x y z w := EnrichedCategory.assoc x.down y.down z.down w.down
  homEquiv {x y} := eHomEquiv V (C := D) (X := x.down) (Y := y.down)
  homEquiv_id x := eHomEquiv_id V x.down
  homEquiv_comp f g := eHomEquiv_comp V (C := D) f g

attribute [local instance] liftObjectsEnrichment

section Model

variable (D : Type v) [Category.{h} D] [EnrichedOrdinaryCategory V D]
  [ModelCategory D]

/-- Lift the original Hom objects to the common universe of objects and simplices. -/
@[expose] def liftedModelEnrichment : SmallSimplicialCategory.{max u v} := by
  exact @HigherToposTheory.simplicialEnrichmentULift.{u,v} (ULift.{u} D)
    (liftObjectsEnrichment D).toEnrichedCategory

private abbrev U := ForgetEnrichment W (liftedModelEnrichment D)

private def down : U D ≌ D :=
  (ForgetEnrichment.equiv W (D := TransportEnrichment L (ULift.{u} D))).trans
    ((TransportEnrichment.ofOrdinaryEnrichedCategoryEquiv (ULift.{u} D) L).trans
      (CategoryTheory.ULift.equivalence (C := D)).symm)

private local instance : CategoryWithCofibrations (U D) :=
  ⟨(cofibrations D).inverseImage (down D).functor⟩

private local instance : CategoryWithFibrations (U D) :=
  ⟨(fibrations D).inverseImage (down D).functor⟩

private local instance : CategoryWithWeakEquivalences (U D) :=
  ⟨(weakEquivalences D).inverseImage (down D).functor⟩

/-- The original model structure transported along the equivalence on underlying categories. -/
@[instance_reducible] def liftedModelCategory : ModelCategory (ForgetEnrichment W (liftedModelEnrichment D)) := by
  exact ModelCategory.transport (down D) rfl rfl rfl

attribute [local instance] liftedModelCategory

omit [ModelCategory D] in
private theorem whiskerLeft_down (a : U D) {x y : U D} (p : x ⟶ y) :
    eHomWhiskerLeft W a p =
      (L).map (eHomWhiskerLeft V ((down D).functor.obj a) ((down D).functor.map p)) := by
  refine Eq.trans ?_ (liftWhiskerLeft (D := ULift.{u} D) a ((down D).functor.map p))
  unfold eHomWhiskerLeft
  rw [show eHomEquiv W (C := U D) p =
      eHomEquiv W (C := TransportEnrichment L (ULift.{u} D)) ((down D).functor.map p) from
    ((eHomEquiv W (C := TransportEnrichment L (ULift.{u} D))).apply_symm_apply _).symm]
  rfl

omit [ModelCategory D] in
private theorem whiskerRight_down {a b : U D} (i : a ⟶ b) (x : U D) :
    eHomWhiskerRight W i x =
      (L).map (eHomWhiskerRight V ((down D).functor.map i) ((down D).functor.obj x)) := by
  refine Eq.trans ?_ (liftWhiskerRight (D := ULift.{u} D) ((down D).functor.map i) x)
  unfold eHomWhiskerRight
  rw [show eHomEquiv W (C := U D) i =
      eHomEquiv W (C := TransportEnrichment L (ULift.{u} D)) ((down D).functor.map i) from
    ((eHomEquiv W (C := TransportEnrichment L (ULift.{u} D))).apply_symm_apply _).symm]
  rfl

private def liftedHomAxiom (T : SimplicialTensorCotensor (C := D)) (hT : T.IsModelCompatible) :
    SimplicialModelHomAxiom (liftedModelEnrichment D) where
  homTerminal a := by
    let : ((eHomFunctor V D).obj (op ((down D).functor.obj a))).IsRightAdjoint :=
      (T.tensorHom.adj ((down D).functor.obj a)).isRightAdjoint
    have h₀ : IsTerminal (((down D).functor.obj a) ⟶[V] (⊤_ D)) :=
      IsTerminal.isTerminalObj ((eHomFunctor V D).obj _) _ terminalIsTerminal
    have h₁ : IsTerminal ((down D).functor.obj (⊤_ (U D))) :=
      IsTerminal.isTerminalObj (down D).functor _ terminalIsTerminal
    let F := (eHomFunctor V D).obj (op ((down D).functor.obj a))
    exact IsTerminal.isTerminalObj L _
      (h₀.ofIso (F.mapIso (terminalIsTerminal.uniqueUpToIso h₁)))
  initialHom b := by
    have h₀ := SimplicialTensorCotensor.tensorInitialHom T ((down D).functor.obj b)
    have h₁ : IsInitial ((down D).functor.obj (⊥_ (U D))) :=
      IsInitial.isInitialObj (down D).functor _ initialIsInitial
    let F := (eHomFunctor V D).flip.obj ((down D).functor.obj b)
    exact IsTerminal.isTerminalObj L _
      (h₀.ofIso (F.mapIso (h₁.uniqueUpToIso initialIsInitial).op))
  homGap {a b x y} i p hi hp := by
    let I := (down D).functor.map i
    let P := (down D).functor.map p
    let : Cofibration I := (cofibration_iff _).2 ((cofibration_iff i).1 hi)
    let : Fibration P := (fibration_iff _).2 ((fibration_iff p).1 hp)
    let g := SimplicialTensorCotensor.mappingComparison I P
    have h₀ := (L).map_isPullback
      (IsPullback.of_hasPullback (eHomWhiskerLeft V ((down D).functor.obj a) P)
        (eHomWhiskerRight V I ((down D).functor.obj y)))
    have h₁ := (whiskerRight_down D i y).symm ▸
      ((whiskerLeft_down D a p).symm ▸ h₀)
    let E := h₁.isoPullback
    have h : (L).map g ≫ E.hom = simplicialModelHomGap i p := by
      apply pullback.hom_ext
      · rw [simplicialModelHomGap, pullback.lift_fst, Category.assoc]
        rw [show E.hom ≫ pullback.fst _ _ = _ from h₁.isoPullback_hom_fst,
          ← Functor.map_comp, whiskerRight_down]
        exact congrArg (L).map ((Functor.PullbackObjObj.ofHasPullback (eHomFunctor V D) I P).π_fst)
      · rw [simplicialModelHomGap, pullback.lift_snd, Category.assoc]
        rw [show E.hom ≫ pullback.snd _ _ = _ from h₁.isoPullback_hom_snd,
          ← Functor.map_comp, whiskerLeft_down]
        exact congrArg (L).map ((Functor.PullbackObjObj.ofHasPullback (eHomFunctor V D) I P).π_snd)
    rw [← h]
    constructor
    · let : Fibration g := SimplicialTensorCotensor.mappingComparison_fibration T hT I P
      let : Fibration ((L).map g) := liftFibration g
      infer_instance
    · intro H
      have H' : WeakEquivalence I ∨ WeakEquivalence P :=
        H.imp (fun hi ↦ (weakEquivalence_iff _).2 ((weakEquivalence_iff i).1 hi))
          (fun hp ↦ (weakEquivalence_iff _).2 ((weakEquivalence_iff p).1 hp))
      have Hg := SimplicialTensorCotensor.mappingComparison_trivial T hT I P H'
      exact ((MorphismProperty.monomorphisms W).rlp).comp_mem _ _
        (liftTrivialFibration g Hg) (MorphismProperty.of_isIso _ _)


private theorem isCofibrant_down (a : U D) :
    IsCofibrant a ↔ IsCofibrant ((down D).functor.obj a) :=
  ((cofibration_iff (initial.to a)).trans
    (cofibration_iff ((down D).functor.map (initial.to a))).symm).trans
      (isCofibrant_iff_of_isInitial _ (IsInitial.isInitialObj (down D).functor _
        initialIsInitial)).symm

private theorem isFibrant_down (a : U D) :
    IsFibrant a ↔ IsFibrant ((down D).functor.obj a) :=
  ((fibration_iff (terminal.from a)).trans
    (fibration_iff ((down D).functor.map (terminal.from a))).symm).trans
      (isFibrant_iff_of_isTerminal _ (IsTerminal.isTerminalObj (down D).functor _
        terminalIsTerminal)).symm

/-- The image of the original bifibrant object in the lifted model presentation. -/
def liftedApex (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :
    DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment D) :=
  let a := (down D).inverse.obj z
  ⟨ForgetEnrichment.to W a, (isCofibrant_down D a).2 hz.1, (isFibrant_down D a).2 hz.2⟩

/-- The strict bifibrant slice in the common universe of the object type and
the simplicial enrichment. -/
abbrev comparisonSource (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :=
  BifibrantSliceNerve.fibratingSlice (liftedApex D z hz)

/-- The canonical comparison formed from the original model category, in the
common universe of its objects and mapping simplices. -/
def comparisonInObjectUniverse (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :
    simplicialNerveFunctor.obj (comparisonSource D z hz) ⟶
      leftJoinExtensions (EnrichedOver.nervePoint
        (ForgetEnrichment.of W (liftedApex D z hz))) :=
  BifibrantSliceNerve.comparison (liftedApex D z hz)

/-- HTT Lemma 6.1.3.13 with independent universes for objects, ordinary arrows
and mapping simplices. -/
theorem categoricalEquivalenceInObjectUniverse
    (h : IsSimplicialModelCategory.{u} D) (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :
    SimplicialMap.IsCategoricalEquivalence (comparisonInObjectUniverse D z hz) := by
  obtain ⟨T, hT⟩ := h
  exact BifibrantSliceNerve.categoricalEquivalence (liftedHomAxiom D T hT)
    (liftedApex D z hz)

section Slice

variable {D} {z : D} {hz : IsCofibrant z ∧ IsFibrant z}

private abbrev liftedSliceArrow (a : comparisonSource D z hz) :=
  BifibrantSliceNerve.originalSliceArrow (liftedApex D z hz) a

/-- Recover the original object and the original structure arrow of a
bifibrant slice object. -/
def originalArrow (a : comparisonSource D z hz) : Over z :=
  Over.mk ((down D).functor.map (liftedSliceArrow a).hom)

/-- The actual arrow is bifibrant for the slice model structure of the
original ordinary category. -/
theorem originalArrow_bifibrant (a : comparisonSource D z hz) :
    IsCofibrant (originalArrow a) ∧ IsFibrant (originalArrow a) := by
  have h := BifibrantSliceNerve.originalSliceBifibrant (liftedApex D z hz) a
  let h' := (BifibrantSliceNerve.overBifibrant_iff _).1 h
  refine (BifibrantSliceNerve.overBifibrant_iff _).2
    ⟨(isCofibrant_down D _).1 h'.1, ?_⟩
  exact (fibration_iff _).2 ((fibration_iff (liftedSliceArrow a).hom).1 h'.2)

omit [ModelCategory D] in
private theorem down_up_arrow {X Y : D} (f : X ⟶ Y) :
    (down D).functor.map ((down D).inverse.map f) = f :=
  (eHomEquiv W (C := TransportEnrichment L (ULift.{u} D))).symm_apply_apply _

/-- Every bifibrant arrow of the original induced model slice defines a
source vertex, using its original arrow and the existing model structure. -/
def ofOriginalArrow (f : Over z) (hs : IsCofibrant f ∧ IsFibrant f) :
    comparisonSource D z hz := by
  let h := (BifibrantSliceNerve.overBifibrant_iff f.hom).1 hs
  let f' := (down D).inverse.map f.hom
  let ho : IsCofibrant ((down D).inverse.obj f.left) :=
    (isCofibrant_down D _).2 h.1
  let hp : Fibration f' := (fibration_iff _).2 (show fibrations D ((down D).functor.map f') by
    rw [down_up_arrow]
    exact (fibration_iff f.hom).1 h.2)
  exact BifibrantSliceNerve.ofOriginalSlice (liftedApex D z hz) f'
    ((BifibrantSliceNerve.overBifibrant_iff _).2 ⟨ho, hp⟩)

/-- Recovering the original slice object from its representative preserves
the actual structure arrow. -/
theorem originalArrow_ofOriginalArrow (f : Over z) (hf : IsCofibrant f ∧ IsFibrant f) :
    originalArrow (ofOriginalArrow (hz := hz) f hf) = f := by
  have hleg : (liftedSliceArrow (ofOriginalArrow (hz := hz) f hf)).hom =
      (down D).inverse.map f.hom :=
    BifibrantSliceNerve.bifibrantInclusion_fromMap _
  change Over.mk ((down D).functor.map (liftedSliceArrow _).hom) = f
  have h := (congrArg (fun j ↦ (down D).functor.map j) hleg).trans (down_up_arrow f.hom)
  exact (congrArg Over.mk h).trans (by obtain ⟨X, ⟨⟨⟩⟩, f⟩ := f; rfl)

omit [ModelCategory D] in
private theorem point_down {X Y : U D} (f : X ⟶ Y) :
    eHomEquiv W f = Functor.LaxMonoidal.ε L ≫ (L).map (eHomEquiv V ((down D).functor.map f)) := by
  let X' : TransportEnrichment L (ULift.{u} D) := X
  let Y' : TransportEnrichment L (ULift.{u} D) := Y
  let g : X' ⟶ Y' := (down D).functor.map f
  exact (((eHomEquiv W (C := TransportEnrichment L (ULift.{u} D))).apply_symm_apply _).symm :
    eHomEquiv W f = eHomEquiv W g).trans (liftUnitHom_apply _ _)

private theorem strictPostcompose_down (a b : comparisonSource D z hz) :
    eHomWhiskerLeft W a.val.left b.val.hom =
      (L).map (eHomWhiskerLeft V (originalArrow a).left (originalArrow b).hom) := by
  change eHomWhiskerLeft W (liftedSliceArrow a).left (liftedSliceArrow b).hom = _
  exact whiskerLeft_down D _ _

private theorem strictPoint_down (a : comparisonSource D z hz) :
    eHomEquiv W a.val.hom =
      Functor.LaxMonoidal.ε L ≫ (L).map (eHomEquiv V (originalArrow a).hom) := by
  change eHomEquiv W (liftedSliceArrow a).hom = _
  exact point_down _

private abbrev strictOriginalHom (a b : comparisonSource D z hz) :=
  pullback (eHomWhiskerLeft V (originalArrow a).left (originalArrow b).hom)
    (eHomEquiv V (originalArrow a).hom)

private theorem preservedStrictPullback (a b : comparisonSource D z hz) :
    IsPullback ((L).map (pullback.fst (eHomWhiskerLeft V (originalArrow a).left
        (originalArrow b).hom) (eHomEquiv V (originalArrow a).hom)))
      (CartesianMonoidalCategory.toUnit ((L).obj (strictOriginalHom a b)))
      (eHomWhiskerLeft W a.val.left b.val.hom) (eHomEquiv W a.val.hom) := by
  let f := eHomWhiskerLeft V (originalArrow a).left (originalArrow b).hom
  let g := eHomEquiv V (originalArrow a).hom
  have H := (L).map_isPullback (IsPullback.of_hasPullback f g)
  refine H.of_iso (Iso.refl _) (Iso.refl _) (Functor.Monoidal.εIso L).symm (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
    (by simp only [Iso.refl_hom, Category.id_comp]; apply CartesianMonoidalCategory.toUnit_unique) ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
      (strictPostcompose_down a b).symm
  · rw [strictPoint_down, Iso.refl_hom, Category.comp_id]
    change (L).map g = (Functor.Monoidal.εIso L).inv ≫
      (Functor.Monoidal.εIso L).hom ≫ (L).map g
    rw [Iso.inv_hom_id_assoc]

/-- The common-universe enriched Hom is the lift of the original strict fiber
of postcomposition over the original structure arrow. -/
def strictMappingIso (a b : comparisonSource D z hz) :
    (L).obj (pullback (eHomWhiskerLeft V (originalArrow a).left (originalArrow b).hom)
      (eHomEquiv V (originalArrow a).hom)) ≅ (a ⟶[W] b) := by
  change _ ≅ pullback (eHomWhiskerLeft W a.val.left b.val.hom) (eHomEquiv W a.val.hom)
  exact (preservedStrictPullback a b).isoPullback

/-- The Hom between domains in the lifted model is the lift of the original Hom. -/
theorem originalDomainHom_eq (a b : comparisonSource D z hz) :
    (L).obj ((originalArrow a).left ⟶[V] (originalArrow b).left) =
      (BifibrantSliceNerve.projection (liftedApex D z hz)).obj a ⟶[W]
        (BifibrantSliceNerve.projection (liftedApex D z hz)).obj b := by
  rfl

/-- The Hom containing a structure arrow is lifted with its original domain
and the original slice apex. -/
theorem originalLegHom_eq (a : comparisonSource D z hz) :
    (L).obj ((originalArrow a).left ⟶[V] z) =
      (BifibrantSliceNerve.projection (liftedApex D z hz)).obj a ⟶[W] liftedApex D z hz := by
  rfl

/-- The isomorphism of strict fibers commutes with the actual inclusion into
the enriched Hom between the domains. -/
theorem strictMappingIso_projection (a b : comparisonSource D z hz) :
    (strictMappingIso a b).hom ≫
        (BifibrantSliceNerve.projection (liftedApex D z hz)).map a b =
      (L).map (pullback.fst (eHomWhiskerLeft V (originalArrow a).left (originalArrow b).hom)
        (eHomEquiv V (originalArrow a).hom)) ≫ eqToHom (originalDomainHom_eq a b) := by
  rw [show eqToHom (originalDomainHom_eq a b) = 𝟙 _ from rfl, Category.comp_id]
  change (strictMappingIso a b).hom ≫ pullback.fst _ _ = _
  exact (preservedStrictPullback a b).isoPullback_hom_fst

/-- At a vertex, the comparison sends the original structure arrow to its
actual coherent edge, with its unit point transported to the nerve universe. -/
theorem comparisonInObjectUniverse_vertex (a : comparisonSource D z hz) :
    overcategoryConeDiagram (EnrichedOver.nervePoint
        (ForgetEnrichment.of W (liftedApex D z hz)))
      ((comparisonInObjectUniverse D z hz).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (comparisonSource D z hz)).symm a)) =
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
      (coherentNerveEdgeOfPoint
        (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment D))
        (b := (BifibrantSliceNerve.projection (liftedApex D z hz)).obj a)
        (c := liftedApex D z hz)
        (Functor.LaxMonoidal.ε L ≫ (L).map (eHomEquiv V (C := D) (originalArrow a).hom) ≫
          eqToHom (originalLegHom_eq a))).val := by
  rw [show eqToHom (originalLegHom_eq a) = 𝟙 _ from rfl, Category.comp_id]
  have h := BifibrantSliceNerve.comparison_ofFibration a.val.hom a.property
  exact h.trans (congrArg (fun q ↦ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
    (coherentNerveEdgeOfPoint (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment D))
      (b := a.val.left) (c := liftedApex D z hz) q).val) (strictPoint_down a))

end Slice
end Model
end HigherToposTheory.BifibrantSliceNerve
