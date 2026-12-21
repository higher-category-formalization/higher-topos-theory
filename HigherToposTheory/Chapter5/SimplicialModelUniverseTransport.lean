module

public import HigherToposTheory.Chapter5.DerivedQuillenAdjunction
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.GeometricKanLifting

/-!
# Transport of simplicial model Hom axioms

The ordinary enrichment equivalence transports the original model structure.
The pullback comparison for the two original whiskering maps lifts along
the monoidal simplicial-set universe functor.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open LeanFormalizations.Quasicategories MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

universe u v

namespace HigherToposTheory.SplitUniverseQuillen

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{max u v}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{v, u}

theorem fibration_ulift {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration ((L).map p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  let a := uliftHornIso.{u, v} (n + 1) i
  let b := uliftStdIso.{u, v} ⦋n + 1⦌
  let ff := fullyFaithfulSSetULift.{u, v}
  let k := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk ((L).map k) ≅ Arrow.mk (SSet.horn.{max u v} (n + 1) i).ι :=
    Arrow.isoMk a b (uliftHornIso_ι (n + 1) i).symm
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).mp
  refine ⟨fun {f g} sq ↦ ?_⟩
  have down : CommSq (ff.preimage f) k p (ff.preimage g) := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, sq.w]
  have hk : HasLiftingProperty k p :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 (by infer_instance) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J _ _)
  obtain ⟨l⟩ := (hk.sq_hasLift down).exists_lift
  refine CommSq.HasLift.mk' ⟨(L).map l.l, ?_, ?_⟩
  · rw [← Functor.map_comp, l.fac_left, ff.map_preimage]
  · rw [← Functor.map_comp, l.fac_right, ff.map_preimage]

theorem trivialFibration_ulift {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] (hp : (monomorphisms SSet.{u}).rlp p) :
    Fibration ((L).map p) ∧ (monomorphisms SSet.{max u v}).rlp ((L).map p) := by
  let h := fibration_ulift.{u, v} p
  refine ⟨h, (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 ?_⟩
  exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
    ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 hp)


/-- The original ordinary morphism is sent to its lifted point, using the
unit constraint of the monoidal lift. -/
def liftPointEquiv (X : V) : (𝟙_ V ⟶ X) ≃ (𝟙_ W ⟶ (L).obj X) :=
  fullyFaithfulSSetULift.homEquiv.trans
    (Iso.homCongr (asIso (Functor.LaxMonoidal.ε L)).symm (Iso.refl _))

theorem liftPointEquiv_apply (X : V) (f : 𝟙_ V ⟶ X) :
    liftPointEquiv.{u, v} X f = Functor.LaxMonoidal.ε L ≫ (L).map f := by
  simp [liftPointEquiv, Iso.homCongr_apply]

variable (C : Type (max u v)) [EnrichedCategory V C]

abbrev lifted := simplicialEnrichmentULift.{u, v} C

/-- Forgetting enrichment before or after the lift retains the same objects. -/
def ordinaryEquiv : ForgetEnrichment V C ≌ ForgetEnrichment W (lifted C) :=
  TransportEnrichment.forgetEnrichmentEquiv L C liftPointEquiv liftPointEquiv_apply

@[simp] theorem ordinaryEquiv_obj (a : C) :
    (ordinaryEquiv C).functor.obj (ForgetEnrichment.of V a) = ForgetEnrichment.of (C := lifted C) W a := rfl

@[simp] theorem ordinaryEquiv_inverse_obj (a : C) :
    (ordinaryEquiv C).inverse.obj (ForgetEnrichment.of (C := lifted C) W a) = ForgetEnrichment.of V a := rfl

theorem ordinaryEquiv_homTo {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    ForgetEnrichment.homTo W ((ordinaryEquiv C).functor.map f) =
      Functor.LaxMonoidal.ε L ≫ (L).map (ForgetEnrichment.homTo V f) :=
  liftPointEquiv_apply _ _

abbrev liftFunctor {D : Type (max u v)} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) : lifted C ⟶ lifted D :=
  show EnrichedFunctor W (TransportEnrichment L C) (TransportEnrichment L D) from
    enrichedFunctorTransport L F

private theorem whiskerLeft_point_transport (X Y Z : V) (f : 𝟙_ V ⟶ Y) (m : X ⊗ Y ⟶ Z) :
    (ρ_ ((L).obj X)).inv ≫ (L).obj X ◁ (Functor.LaxMonoidal.ε L ≫ (L).map f) ≫
      Functor.LaxMonoidal.μ L X Y ≫ (L).map m =
      (L).map ((ρ_ X).inv ≫ X ◁ f ≫ m) := by
  simp only [whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, Functor.map_comp]

private theorem whiskerRight_point_transport (X Y Z : V) (f : 𝟙_ V ⟶ X) (m : X ⊗ Y ⟶ Z) :
    (λ_ ((L).obj Y)).inv ≫ (Functor.LaxMonoidal.ε L ≫ (L).map f) ▷ (L).obj Y ≫
      Functor.LaxMonoidal.μ L X Y ≫ (L).map m =
      (L).map ((λ_ Y).inv ≫ f ▷ Y ≫ m) := by
  simp only [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
theorem whiskerLeft_map (a : ForgetEnrichment V C) {b c : ForgetEnrichment V C}
    (f : b ⟶ c) :
    eHomWhiskerLeft W ((ordinaryEquiv C).functor.obj a) ((ordinaryEquiv C).functor.map f) =
      (L).map (eHomWhiskerLeft V a f) := by
  rw [eHomWhiskerLeft, eHomWhiskerLeft]
  change (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo W ((ordinaryEquiv C).functor.map f) ≫
      Functor.LaxMonoidal.μ L (a ⟶[V] b) (b ⟶[V] c) ≫ (L).map (eComp V a b c) = _
  rw [ordinaryEquiv_homTo]
  exact whiskerLeft_point_transport _ _ _ (ForgetEnrichment.homTo V f) (eComp V a b c)

set_option backward.isDefEq.respectTransparency false in
theorem whiskerRight_map {a b : ForgetEnrichment V C} (f : a ⟶ b)
    (c : ForgetEnrichment V C) :
    eHomWhiskerRight W ((ordinaryEquiv C).functor.map f) ((ordinaryEquiv C).functor.obj c) =
      (L).map (eHomWhiskerRight V f c) := by
  rw [eHomWhiskerRight, eHomWhiskerRight]
  change (λ_ _).inv ≫ ForgetEnrichment.homTo W ((ordinaryEquiv C).functor.map f) ▷ _ ≫
      Functor.LaxMonoidal.μ L (a ⟶[V] b) (b ⟶[V] c) ≫ (L).map (eComp V a b c) = _
  rw [ordinaryEquiv_homTo]
  exact whiskerRight_point_transport _ _ _ (ForgetEnrichment.homTo V f) (eComp V a b c)

/-- The original mapping-space pullback comparison, with independent
object and Hom universes. -/
def homGap {A B X Y : ForgetEnrichment V C} (i : A ⟶ B) (p : X ⟶ Y) :
    (B ⟶[V] X) ⟶ pullback (eHomWhiskerLeft V A p) (eHomWhiskerRight V i Y) :=
  pullback.lift (eHomWhiskerRight V i X) (eHomWhiskerLeft V B p)
    (eHom_whisker_exchange V i p).symm

variable [ModelCategory (ForgetEnrichment V C)]

/-- The three original model classes, pulled back along the inverse
of the ordinary enrichment comparison. -/
@[implicit_reducible] def liftedCofibrations : CategoryWithCofibrations (ForgetEnrichment W (lifted C)) :=
  ⟨(cofibrations (ForgetEnrichment V C)).inverseImage (ordinaryEquiv C).inverse⟩

@[implicit_reducible] def liftedFibrations : CategoryWithFibrations (ForgetEnrichment W (lifted C)) :=
  ⟨(fibrations (ForgetEnrichment V C)).inverseImage (ordinaryEquiv C).inverse⟩

@[implicit_reducible] def liftedWeakEquivalences :
    CategoryWithWeakEquivalences (ForgetEnrichment W (lifted C)) :=
  ⟨(weakEquivalences (ForgetEnrichment V C)).inverseImage (ordinaryEquiv C).inverse⟩

attribute [local instance] liftedCofibrations liftedFibrations liftedWeakEquivalences

/-- Transport of the original model category. The class of each lifted
map is determined by its actual preimage under the ordinary equivalence. -/
@[implicit_reducible] def liftedModel : ModelCategory (ForgetEnrichment W (lifted C)) :=
  ModelCategory.transport (ordinaryEquiv C).symm rfl rfl rfl

attribute [local instance] liftedModel

omit [ModelCategory (ForgetEnrichment V C)] in
theorem ordinaryEquiv_inverse_map_map {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    (ordinaryEquiv C).inverse.map ((ordinaryEquiv C).functor.map f) = f := by
  change ForgetEnrichment.homOf V
    ((liftPointEquiv _).symm ((liftPointEquiv _) (ForgetEnrichment.homTo V f))) = f
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem cofibration_map_iff {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    Cofibration ((ordinaryEquiv C).functor.map f) ↔ Cofibration f := by
  rw [cofibration_iff, cofibration_iff]
  change cofibrations _ ((ordinaryEquiv C).inverse.map ((ordinaryEquiv C).functor.map f)) ↔ _
  rw [ordinaryEquiv_inverse_map_map]
  exact Iff.rfl

@[simp] theorem fibration_map_iff {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    Fibration ((ordinaryEquiv C).functor.map f) ↔ Fibration f := by
  rw [fibration_iff, fibration_iff]
  change fibrations _ ((ordinaryEquiv C).inverse.map ((ordinaryEquiv C).functor.map f)) ↔ _
  rw [ordinaryEquiv_inverse_map_map]
  exact Iff.rfl

@[simp] theorem weakEquivalence_map_iff {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    WeakEquivalence ((ordinaryEquiv C).functor.map f) ↔ WeakEquivalence f := by
  rw [weakEquivalence_iff, weakEquivalence_iff]
  change weakEquivalences _ ((ordinaryEquiv C).inverse.map ((ordinaryEquiv C).functor.map f)) ↔ _
  rw [ordinaryEquiv_inverse_map_map]
  exact Iff.rfl

/-- The mapping-space form of the simplicial model axioms, in the
original enrichment. Tensor and cotensor existence imply the terminal
conditions in the original Hom universe. -/
structure HomAxioms where
  homTerminal (a : ForgetEnrichment V C) : IsTerminal (a ⟶[V] (⊤_ (ForgetEnrichment V C)))
  initialHom (b : ForgetEnrichment V C) : IsTerminal ((⊥_ (ForgetEnrichment V C)) ⟶[V] b)
  gap {A B X Y : ForgetEnrichment V C} (i : A ⟶ B) (p : X ⟶ Y)
      [Cofibration i] [Fibration p] :
    Fibration (homGap C i p) ∧
      ((WeakEquivalence i ∨ WeakEquivalence p) → (monomorphisms V).rlp (homGap C i p))

omit [ModelCategory (ForgetEnrichment V C)] in
set_option backward.isDefEq.respectTransparency false in
def gapArrowIso {A B X Y : ForgetEnrichment V C} (i : A ⟶ B) (p : X ⟶ Y) :
    Arrow.mk ((L).map (homGap C i p)) ≅ Arrow.mk
      (simplicialModelHomGap (C := lifted C) ((ordinaryEquiv C).functor.map i)
        ((ordinaryEquiv C).functor.map p)) := by
  change Arrow.mk ((L).map (homGap C i p)) ≅ Arrow.mk (pullback.lift _ _ _)
  let f := eHomWhiskerLeft V A p
  let g := eHomWhiskerRight V i Y
  let e : pullback ((L).map f) ((L).map g) ≅ _ :=
    pullback.congrHom (whiskerLeft_map C A p).symm (whiskerRight_map C i Y).symm
  letI : PreservesLimit (cospan f g) (L) := by
    unfold SSet.uliftFunctor
    infer_instance
  let j := asIso (pullbackComparison (L) f g) ≪≫ e
  refine Arrow.isoMk (Iso.refl _) j ?_
  rw [Iso.refl_hom, Category.id_comp]
  apply pullback.hom_ext
  · simp [j, e, f, g, homGap, whiskerRight_map]
  · simp [j, e, f, g, homGap, whiskerLeft_map]

set_option backward.isDefEq.respectTransparency false in
/-- The exact Hom gap axioms suffice for the model on the lifted enrichment. -/
def HomAxioms.lift (h : HomAxioms C) : SimplicialModelHomAxiom (lifted C) where
  homTerminal a := by
    let R := (ordinaryEquiv C).inverse
    let t : IsTerminal (R.obj (⊤_ (ForgetEnrichment W (lifted C)))) :=
      terminalIsTerminal.isTerminalObj R _
    let k := ((eHomFunctor V (ForgetEnrichment V C)).obj (Opposite.op (R.obj a))).mapIso
      (terminalIsTerminal.uniqueUpToIso t)
    exact (IsTerminal.isTerminalObj L _ ((h.homTerminal (R.obj a)).ofIso k))
  initialHom b := by
    let R := (ordinaryEquiv C).inverse
    let t : IsInitial (R.obj (⊥_ (ForgetEnrichment W (lifted C)))) :=
      initialIsInitial.isInitialObj R _
    let k := ((eHomFunctor V (ForgetEnrichment V C)).flip.obj (R.obj b)).mapIso
      ((initialIsInitial.uniqueUpToIso t).op.symm)
    exact (IsTerminal.isTerminalObj L _ ((h.initialHom (R.obj b)).ofIso k))
  homGap {A B X Y} i p _ _ := by
    let E := ordinaryEquiv C
    let i₀ := E.inverse.map i
    let p₀ := E.inverse.map p
    let : Cofibration i₀ := ⟨mem_cofibrations i⟩
    let : Fibration p₀ := ⟨mem_fibrations p⟩
    have hi : E.functor.map i₀ = i := by
      change ForgetEnrichment.homOf W
        ((liftPointEquiv _) ((liftPointEquiv _).symm (ForgetEnrichment.homTo W i))) = i
      rw [Equiv.apply_symm_apply]
      rfl
    have hp : E.functor.map p₀ = p := by
      change ForgetEnrichment.homOf W
        ((liftPointEquiv _) ((liftPointEquiv _).symm (ForgetEnrichment.homTo W p))) = p
      rw [Equiv.apply_symm_apply]
      rfl
    let e := gapArrowIso C i₀ p₀
    have hgap := h.gap i₀ p₀
    let := hgap.1
    have hr : Fibration ((L).map (homGap C i₀ p₀)) := fibration_ulift _
    have hf : Fibration (simplicialModelHomGap (C := lifted C) i p) := by
      rw [← hi, ← hp, SSet.modelCategoryQuillen.fibration_iff]
      intro M N j hj
      exact (HasLiftingProperty.iff_of_arrow_iso_right j e).1
        ((SSet.modelCategoryQuillen.fibration_iff _).1 hr _ hj)
    refine ⟨hf, fun hw M N j hj ↦ ?_⟩
    have hw₀ : WeakEquivalence i₀ ∨ WeakEquivalence p₀ :=
      hw.elim (fun h ↦ .inl ⟨h.1⟩) (fun h ↦ .inr ⟨h.1⟩)
    rw [← hi, ← hp]
    exact (HasLiftingProperty.iff_of_arrow_iso_right j e).1
      ((trivialFibration_ulift _ (hgap.2 hw₀)).2 j hj)

end HigherToposTheory.SplitUniverseQuillen
