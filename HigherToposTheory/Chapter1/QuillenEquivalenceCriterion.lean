module

public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# The Quillen equivalence criterion

[HTT Proposition A.2.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=835).
Brown factorization gives absolute derivability from the two left Quillen preservation
conditions. The derived comparison maps then identify the weak-equivalence test with
invertibility of the derived unit and counit.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}

/-- A left adjoint is left Quillen when it preserves cofibrations and trivial cofibrations. -/
structure IsQuillenAdjunction (_adj : F ⊣ G) : Prop where
  map_cofibration : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    cofibrations C f → cofibrations D (F.map f)
  map_trivialCofibration : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    trivialCofibrations C f → trivialCofibrations D (F.map f)

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem localization_isIso {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    IsIso ((Q[C]).map f) :=
  Localization.inverts (Q[C]) (weakEquivalences C) f (mem_weakEquivalences f)

private theorem weakEquivalence_of_localization_isIso_of_cofibration {X Y : C}
    [IsCofibrant X] [IsCofibrant Y] [IsFibrant X] [IsFibrant Y]
    (i : X ⟶ Y) [Cofibration i] [IsIso ((Q[C]).map i)] : WeakEquivalence i := by
  let L := Q[C]
  obtain ⟨r₀, hr₀⟩ := map_surjective_of_isLocalization (X := Y) (Y := X) L (inv (L.map i))
  have h₀ : RightHomotopyRel (i ≫ r₀) (𝟙 X) :=
    (RightHomotopyRel.iff_map_eq L X X).2 (by
      rw [L.map_comp, hr₀, IsIso.hom_inv_id, L.map_id])
  obtain ⟨P, _, ⟨H⟩⟩ := h₀.exists_good_pathObject
  obtain ⟨r, H', hr⟩ := H.homotopy_extension i r₀ rfl
  have hir : i ≫ r = 𝟙 X := by
    calc
      i ≫ r = (i ≫ H'.h) ≫ P.p₁ := by rw [Category.assoc, H'.h₁]
      _ = 𝟙 X := by rw [hr, H.h₁]
  have he : L.map r = inv (L.map i) :=
    ((RightHomotopyRel.iff_map_eq L Y X).1 H'.rightHomotopyRel).symm.trans hr₀
  have h₁ : RightHomotopyRel (r ≫ i) (𝟙 Y) :=
    (RightHomotopyRel.iff_map_eq L Y Y).2 (by
      rw [L.map_comp, he, IsIso.inv_hom_id, L.map_id])
  obtain ⟨_, ⟨J⟩⟩ := h₁
  have hw : WeakEquivalence (r ≫ i) := J.weakEquivalence_iff.2 inferInstance
  let ret : RetractArrow i (r ≫ i) :=
    { i := Arrow.homMk i (𝟙 Y) (by simp [reassoc_of% hir])
      r := Arrow.homMk r (𝟙 Y) (by simp)
      retract := by ext <;> simp [hir] }
  exact (weakEquivalence_iff _).2 (MorphismProperty.of_retract ret (mem_weakEquivalences _))

private theorem weakEquivalence_of_localization_isIso_of_bifibrant_source {X Y : C}
    [IsCofibrant X] [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) [IsIso ((Q[C]).map f)] :
    WeakEquivalence f := by
  let fac := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
  have : Cofibration fac.i := (cofibration_iff _).2 fac.hi
  have : Fibration fac.p := ((mem_trivialFibrations_iff _).1 fac.hp).1
  have : WeakEquivalence fac.p := ((mem_trivialFibrations_iff _).1 fac.hp).2
  have : IsCofibrant fac.Z := isCofibrant_of_cofibration fac.i
  have : IsFibrant fac.Z := isFibrant_of_fibration fac.p
  have : IsIso ((Q[C]).map fac.p) := localization_isIso fac.p
  have : IsIso ((Q[C]).map fac.i) := (isIso_comp_right_iff _ _).1 (by
    rw [← Functor.map_comp, fac.fac]
    infer_instance)
  have : WeakEquivalence fac.i := weakEquivalence_of_localization_isIso_of_cofibration fac.i
  rw [← fac.fac]
  infer_instance

/-- A map in a model category is a weak equivalence precisely when its image in the
    weak-equivalence localization is invertible. -/
theorem weakEquivalence_iff_localization_isIso {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso ((Q[C]).map f) := by
  refine ⟨fun _ => localization_isIso f, fun hf => ?_⟩
  let p := CofibrantObject.HoCat.pResolutionObj X
  let i := FibrantObject.HoCat.iResolutionObj Y
  let j := FibrantObject.HoCat.iResolutionObj (CofibrantObject.HoCat.resolutionObj X)
  have : IsCofibrant (FibrantObject.HoCat.resolutionObj
      (CofibrantObject.HoCat.resolutionObj X)) := isCofibrant_of_cofibration j
  let sq : CommSq (p ≫ f ≫ i) j (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let g := sq.lift
  have hg : j ≫ g = p ≫ f ≫ i := sq.fac_left
  have : IsIso ((Q[C]).map p) := localization_isIso p
  have : IsIso ((Q[C]).map i) := localization_isIso i
  have : IsIso ((Q[C]).map j) := localization_isIso j
  have : IsIso ((Q[C]).map g) := (isIso_comp_left_iff _ _).1 (by
    rw [← Functor.map_comp, hg, Functor.map_comp, Functor.map_comp]
    infer_instance)
  have : WeakEquivalence g := weakEquivalence_of_localization_isIso_of_bifibrant_source g
  have hcomp : WeakEquivalence (p ≫ f ≫ i) := by
    rw [← hg]
    infer_instance
  exact (weakEquivalence_postcomp_iff f i).1
    ((weakEquivalence_precomp_iff p (f ≫ i)).1 hcomp)

/-- **Ken Brown's lemma.** A functor which sends trivial cofibrations with cofibrant source to weak
equivalences sends weak equivalences between cofibrant objects to weak equivalences. -/
theorem map_weakEquivalence_of_trivialCofibrations
    (hF : ∀ ⦃X Y : C⦄ [IsCofibrant X] (i : X ⟶ Y), trivialCofibrations C i →
      WeakEquivalence (F.map i))
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (F.map f) := by
  let fac := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have : WeakEquivalence (F.map fac.i) :=
    hF _ ((mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 fac.hi, inferInstance⟩)
  have : WeakEquivalence (F.map fac.s) :=
    hF _ ((mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩)
  have : WeakEquivalence (F.map fac.p) :=
    weakEquivalence_of_precomp_of_fac (by
      rw [← F.map_comp, fac.s_p, F.map_id] : F.map fac.s ≫ F.map fac.p = 𝟙 _)
  rw [← fac.fac, F.map_comp]
  infer_instance

namespace IsQuillenAdjunction

variable {adj : F ⊣ G} (h : IsQuillenAdjunction adj)

include h

/-- The right adjoint of a Quillen adjunction preserves trivial fibrations. -/
theorem map_trivialFibration {X Y : D} (f : X ⟶ Y)
    (hf : trivialFibrations D f) : trivialFibrations C (G.map f) := by
  rw [← cofibrations_rlp]
  intro A B i hi
  apply (adj.hasLiftingProperty_iff i f).mp
  rw [← cofibrations_rlp] at hf
  exact hf _ (h.map_cofibration i hi)

/-- The left adjoint of a Quillen adjunction preserves weak equivalences between
cofibrant objects by Ken Brown’s lemma. -/
theorem map_cofibrant_weakEquivalence {X Y : C} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (F.map f) :=
  map_weakEquivalence_of_trivialCofibrations
    (fun _ _ _ i hi ↦ ((mem_trivialCofibrations_iff _).1 (h.map_trivialCofibration i hi)).2) f

/-- The right adjoint of a Quillen adjunction preserves weak equivalences between
fibrant objects by Ken Brown’s lemma. -/
theorem map_fibrant_weakEquivalence {X Y : D} [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (G.map f) := by
  let fac := Classical.choice (inferInstance : Nonempty (FibrantBrownFactorization f))
  have hp : trivialFibrations D fac.p :=
    (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 fac.hp, inferInstance⟩
  have hr : trivialFibrations D fac.r := (mem_trivialFibrations_iff _).2
    ⟨inferInstance, inferInstance⟩
  have : WeakEquivalence (G.map fac.p) :=
    ((mem_trivialFibrations_iff _).1 (h.map_trivialFibration _ hp)).2
  have : WeakEquivalence (G.map fac.r) :=
    ((mem_trivialFibrations_iff _).1 (h.map_trivialFibration _ hr)).2
  have : WeakEquivalence (G.map fac.i) :=
    weakEquivalence_of_postcomp_of_fac (by
      rw [← G.map_comp, fac.i_r, G.map_id] : G.map fac.i ≫ G.map fac.r = 𝟙 _)
  have eq := G.congr_map fac.fac
  rw [G.map_comp] at eq
  rw [← eq]
  infer_instance

private theorem derivesLeft : (CofibrantObject.localizerMorphism C).Derives (F ⋙ Q[D]) := by
  intro X Y f hf
  change IsIso ((Q[D]).map (F.map f.hom))
  apply Localization.inverts (Q[D]) (weakEquivalences D)
  rw [← weakEquivalence_iff]
  have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).2 hf
  exact h.map_cofibrant_weakEquivalence f.hom

private theorem derivesRight : (FibrantObject.localizerMorphism D).Derives (G ⋙ Q[C]) := by
  intro X Y f hf
  change IsIso ((Q[C]).map (G.map f.hom))
  apply Localization.inverts (Q[C]) (weakEquivalences C)
  rw [← weakEquivalence_iff]
  have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).2 hf
  exact h.map_fibrant_weakEquivalence f.hom

/-- The total left derived functor between the actual weak-equivalence localizations. -/
noncomputable def leftDerived : (weakEquivalences C).Localization ⥤
    (weakEquivalences D).Localization :=
  letI := h.derivesLeft.hasPointwiseLeftDerivedFunctor
  (F ⋙ Q[D]).totalLeftDerived (Q[C]) (weakEquivalences C)

/-- The total right derived functor between the actual weak-equivalence localizations. -/
noncomputable def rightDerived : (weakEquivalences D).Localization ⥤
    (weakEquivalences C).Localization :=
  letI := h.derivesRight.hasPointwiseRightDerivedFunctor
  (G ⋙ Q[C]).totalRightDerived (Q[D]) (weakEquivalences D)

/-- The comparison of the left derived functor with the original left adjoint. -/
noncomputable def leftComparison : Q[C] ⋙ h.leftDerived ⟶ F ⋙ Q[D] :=
  letI := h.derivesLeft.hasPointwiseLeftDerivedFunctor
  (F ⋙ Q[D]).totalLeftDerivedCounit (Q[C]) (weakEquivalences C)

/-- The comparison of the right derived functor with the original right adjoint. -/
noncomputable def rightComparison : G ⋙ Q[C] ⟶ Q[D] ⋙ h.rightDerived :=
  letI := h.derivesRight.hasPointwiseRightDerivedFunctor
  (G ⋙ Q[C]).totalRightDerivedUnit (Q[D]) (weakEquivalences D)

instance isLeftDerivedFunctor :
    h.leftDerived.IsLeftDerivedFunctor h.leftComparison (weakEquivalences C) := by
  let := h.derivesLeft.hasPointwiseLeftDerivedFunctor
  unfold leftDerived leftComparison
  infer_instance

instance isRightDerivedFunctor :
    h.rightDerived.IsRightDerivedFunctor h.rightComparison (weakEquivalences D) := by
  let := h.derivesRight.hasPointwiseRightDerivedFunctor
  unfold rightDerived rightComparison
  infer_instance

/-- The left derived functor agrees with the original functor at cofibrant objects. -/
instance isIso_leftComparison (X : C) [IsCofibrant X] : IsIso (h.leftComparison.app X) :=
  h.derivesLeft.isIso' h.leftComparison (CofibrantObject.mk X)

/-- The right derived functor agrees with the original functor at fibrant objects. -/
instance isIso_rightComparison (Y : D) [IsFibrant Y] : IsIso (h.rightComparison.app Y) :=
  h.derivesRight.isIso_of_isRightDerivedFunctor h.rightComparison (FibrantObject.mk Y)

private theorem derivesLeftComp : (CofibrantObject.localizerMorphism C).Derives
    ((F ⋙ Q[D]) ⋙ h.rightDerived) := by
  intro X Y f hf
  have : IsIso ((F ⋙ Q[D]).map f.hom) := h.derivesLeft f hf
  exact h.rightDerived.map_isIso ((F ⋙ Q[D]).map f.hom)

private theorem derivesRightComp : (FibrantObject.localizerMorphism D).Derives
    ((G ⋙ Q[C]) ⋙ h.leftDerived) := by
  intro X Y f hf
  have : IsIso ((G ⋙ Q[C]).map f.hom) := h.derivesRight f hf
  exact h.leftDerived.map_isIso ((G ⋙ Q[C]).map f.hom)

private theorem isLeftDerivedFunctorComp :
    (h.leftDerived ⋙ h.rightDerived).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight h.leftComparison h.rightDerived)
      (weakEquivalences C) :=
  h.derivesLeftComp.isLeftDerivedFunctor_of_isIso _ (by
    intro X
    dsimp
    infer_instance)

private theorem isRightDerivedFunctorComp :
    (h.rightDerived ⋙ h.leftDerived).IsRightDerivedFunctor
      (Functor.whiskerRight h.rightComparison h.leftDerived ≫ (Functor.associator _ _ _).hom)
      (weakEquivalences D) :=
  h.derivesRightComp.isRightDerivedFunctor_of_isIso _ (by
    intro X
    dsimp
    infer_instance)

/-- The adjunction of the two total derived functors. -/
noncomputable def derivedAdjunction : h.leftDerived ⊣ h.rightDerived :=
  letI := h.isLeftDerivedFunctorComp
  letI := h.isRightDerivedFunctorComp
  adj.derived (weakEquivalences C) (weakEquivalences D) h.leftComparison h.rightComparison

/-- The right derived functor is fully faithful as soon as the derived counit is an isomorphism at
the fibrant objects. -/
theorem rightDerived_full_and_faithful_of_isIso_counit
    (hY : ∀ (Y : D) [IsFibrant Y], IsIso (h.derivedAdjunction.counit.app ((Q[D]).obj Y))) :
    h.rightDerived.Full ∧ h.rightDerived.Faithful := by
  have (B : (weakEquivalences D).Localization) : IsIso (h.derivedAdjunction.counit.app B) := by
    let i := FibrantObject.HoCat.iResolutionObj ((Q[D]).objPreimage B)
    have : IsIso ((Q[D]).map i) := localization_isIso i
    exact (NatTrans.isIso_app_iff_of_iso _
      (((Q[D]).objObjPreimageIso B).symm ≪≫ asIso ((Q[D]).map i))).2 (hY _)
  have : IsIso h.derivedAdjunction.counit := NatIso.isIso_of_isIso_app _
  let e := h.derivedAdjunction.fullyFaithfulROfIsIsoCounit
  exact ⟨e.full, e.faithful⟩

/-- Passing an adjoint pair of maps to the localizations commutes with the derived adjunction. -/
theorem derived_homEquiv {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    h.derivedAdjunction.homEquiv ((Q[C]).obj X) ((Q[D]).obj Y)
      (h.leftComparison.app X ≫ (Q[D]).map f) =
      (Q[C]).map (adj.homEquiv X Y f) ≫ h.rightComparison.app Y := by
  let := h.isLeftDerivedFunctorComp
  let := h.isRightDerivedFunctorComp
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  change ((adj.derivedη (weakEquivalences C) h.leftComparison h.rightComparison).app
      ((Q[C]).obj X) ≫ h.rightDerived.map (h.leftComparison.app X)) ≫
      h.rightDerived.map ((Q[D]).map f) = _
  -- The derived unit equation is paired with naturality of the right comparison.
  rw [Adjunction.derivedη_fac_app, Category.assoc]
  have hn := h.rightComparison.naturality f
  change (Q[C]).map (G.map f) ≫ h.rightComparison.app Y =
    h.rightComparison.app (F.obj X) ≫ h.rightDerived.map ((Q[D]).map f) at hn
  rw [← hn, ← Category.assoc, ← Functor.map_comp, Adjunction.homEquiv_unit]

/-- The point-set weak-equivalence test in the third clause of the proposition. -/
@[expose] def WeakEquivalenceCriterion (_ : IsQuillenAdjunction adj) : Prop :=
  ∀ (X : C) (Y : D) [IsCofibrant X] [IsFibrant Y] (f : X ⟶ G.obj Y),
    WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv X Y).symm f)

private theorem criterion_of_isEquivalence_left [h.leftDerived.IsEquivalence] :
    h.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  let g := (adj.homEquiv X Y).symm f
  have hcomp := h.derived_homEquiv g
  rw [Equiv.apply_symm_apply] at hcomp
  rw [weakEquivalence_iff_localization_isIso, weakEquivalence_iff_localization_isIso,
    ← isIso_comp_right_iff _ (h.rightComparison.app Y),
    ← isIso_comp_left_iff (h.leftComparison.app X), ← hcomp, Adjunction.homEquiv_unit]
  have := h.derivedAdjunction.isEquivalence_right_of_isEquivalence_left
  rw [isIso_comp_left_iff, isIso_iff_of_reflects_iso]

private theorem unit_isIso_on_cofibrant (hc : h.WeakEquivalenceCriterion)
    (X : C) [IsCofibrant X] :
    IsIso (h.derivedAdjunction.unit.app ((Q[C]).obj X)) := by
  let f := FibrantObject.HoCat.iResolutionObj (F.obj X)
  let Y := FibrantObject.HoCat.resolutionObj (F.obj X)
  let g := adj.homEquiv X Y f
  have hg : WeakEquivalence g := (hc X Y g).2 (by
    dsimp [g]
    rw [Equiv.symm_apply_apply]
    infer_instance)
  have : IsIso ((Q[C]).map g) := localization_isIso g
  have : IsIso ((Q[D]).map f) := localization_isIso f
  have hcomp := h.derived_homEquiv f
  change h.derivedAdjunction.homEquiv ((Q[C]).obj X) ((Q[D]).obj Y)
      (h.leftComparison.app X ≫ (Q[D]).map f) =
      (Q[C]).map g ≫ h.rightComparison.app Y at hcomp
  rw [Adjunction.homEquiv_unit] at hcomp
  exact (isIso_comp_right_iff _ _).1 (by rw [hcomp]; infer_instance)

private theorem counit_isIso_on_fibrant (hc : h.WeakEquivalenceCriterion)
    (Y : D) [IsFibrant Y] :
    IsIso (h.derivedAdjunction.counit.app ((Q[D]).obj Y)) := by
  let g := CofibrantObject.HoCat.pResolutionObj (G.obj Y)
  let X := CofibrantObject.HoCat.resolutionObj (G.obj Y)
  let f := (adj.homEquiv X Y).symm g
  have hf : WeakEquivalence f := (hc X Y g).1 inferInstance
  have : IsIso ((Q[C]).map g) := localization_isIso g
  have : IsIso ((Q[D]).map f) := localization_isIso f
  let e := h.derivedAdjunction.homEquiv ((Q[C]).obj X) ((Q[D]).obj Y)
  have hcomp : e (h.leftComparison.app X ≫ (Q[D]).map f) =
      (Q[C]).map g ≫ h.rightComparison.app Y := by
    simpa only [e, f, Equiv.apply_symm_apply] using h.derived_homEquiv f
  have he := congrArg e.symm hcomp
  rw [Equiv.symm_apply_apply] at he
  change _ = (h.derivedAdjunction.homEquiv _ _).symm _ at he
  rw [Adjunction.homEquiv_counit] at he
  exact (isIso_comp_left_iff
    (h.leftDerived.map ((Q[C]).map g ≫ h.rightComparison.app Y)) _).1 (by
      rw [← he]
      infer_instance)

private theorem isEquivalence_left_of_criterion (hc : h.WeakEquivalenceCriterion) :
    h.leftDerived.IsEquivalence := by
  have : ∀ A, IsIso (h.derivedAdjunction.unit.app A) := by
    intro A
    let X := (Q[C]).objPreimage A
    let p := CofibrantObject.HoCat.pResolutionObj X
    have : IsIso ((Q[C]).map p) := localization_isIso p
    let e := asIso ((Q[C]).map p) ≪≫ (Q[C]).objObjPreimageIso A
    exact (NatTrans.isIso_app_iff_of_iso _ e).1 (h.unit_isIso_on_cofibrant hc _)
  have : ∀ B, IsIso (h.derivedAdjunction.counit.app B) := by
    intro B
    let Y := (Q[D]).objPreimage B
    let i := FibrantObject.HoCat.iResolutionObj Y
    have : IsIso ((Q[D]).map i) := localization_isIso i
    let e := ((Q[D]).objObjPreimageIso B).symm ≪≫ asIso ((Q[D]).map i)
    exact (NatTrans.isIso_app_iff_of_iso _ e).2 (h.counit_isIso_on_fibrant hc _)
  exact h.derivedAdjunction.toEquivalence.isEquivalence_functor

/-- **HTT Proposition A.2.5.1, (1) ↔ (2).** The left and right derived functors
are equivalences simultaneously. -/
theorem left_isEquivalence_iff_right :
    h.leftDerived.IsEquivalence ↔ h.rightDerived.IsEquivalence :=
  ⟨fun _ => h.derivedAdjunction.isEquivalence_right_of_isEquivalence_left,
    fun _ => h.derivedAdjunction.isEquivalence_left_of_isEquivalence_right⟩

/-- **HTT Proposition A.2.5.1, (1) ↔ (3).** The left derived functor is an equivalence
exactly when the original adjunction detects weak equivalences on cofibrant and fibrant inputs. -/
theorem left_isEquivalence_iff_criterion :
    h.leftDerived.IsEquivalence ↔ h.WeakEquivalenceCriterion :=
  ⟨fun _ => h.criterion_of_isEquivalence_left, h.isEquivalence_left_of_criterion⟩

/-- **HTT Proposition A.2.5.1, (2) ↔ (3).** The right derived functor is an equivalence
exactly when the original adjunction satisfies the same weak-equivalence criterion. -/
theorem right_isEquivalence_iff_criterion :
    h.rightDerived.IsEquivalence ↔ h.WeakEquivalenceCriterion :=
  h.left_isEquivalence_iff_right.symm.trans h.left_isEquivalence_iff_criterion

end IsQuillenAdjunction

end HigherToposTheory
