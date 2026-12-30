module

public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.KanInvertibility
public import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
public import HigherToposTheory.Chapter3.MarkedPushoutProducts

import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import HigherToposTheory.Chapter3.MarkedInternalHom
import HigherToposTheory.Chapter3.MarkedModelTransport

/-!
# The Joyal model structure is an excellent model category

Formalizes [HTT Example A.3.2.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882)
(April 9, 2017, printed p. 864): equipping simplicial sets with the Joyal model structure and
the Cartesian product yields an excellent model category (`isExcellentModelCategory_joyal`).
The minimal-marking functor `flat : SSet ⥤ MarkedSSet` (`X ↦ X♭`) is a strong monoidal left
Quillen equivalence into the absolute Cartesian model structure on marked simplicial sets,
allowing the invertibility hypothesis to be pulled back from
`MarkedCartesianExcellentModel` (HTT Example A.3.2.22) along the reverse transfer of
HTT Remark A.3.2.21.

## Architecture

Building directly on `HigherToposTheory.MarkedCartesianExcellentModel` (HTT Example A.3.2.22),
we establish:
1. Backward transfer of `EnrichedModel.InvertibilityHypothesis` along a monoidal left Quillen
   equivalence (HTT Remark A.3.2.21), reusing `changeBaseWalkingArrowIso`,
   `changeBaseWalkingIsomorphismIso`, and `changeBaseWalkingArrowIso_inv_comp_walkingArrowToIsomorphism`
   from `MarkedCartesianExcellentModel`.
2. Excellence of `SSet.{u}` with `joyalModelCategory` and the Cartesian product
   (`isExcellentModelCategory_joyal`, HTT Example A.3.2.23):
   - (A1) combinatoriality from `exists_joyalModelCategory`;
   - (A2) cofibrations equal monomorphisms and are stable under products;
   - (A3) categorical equivalences are stable under filtered colimits
     (`isPerfectMorphismClass_categoricalEquivalences`);
   - (A4) Cartesian product is a left Quillen bifunctor (`MarkedSSet.joyal_cartesian_pushoutProduct`);
   - (A5) all objects are cofibrant and `InvertibilityHypothesis` holds, transferred back
     from `MarkedCartesianExcellentModel.absoluteCartesianModelCategory` along the monoidal left
     Quillen equivalence `flat : SSet.{u} ⥤ MarkedSSet.{u}` (`X ↦ X♭`, left adjoint to `forget`).
3. Consequences for Joyal-enriched categories (`exists_joyalEnrichedModel`, `joyalEnrichedModel`,
   `quasicategory_hom_of_isFibrant_joyal`, and `isEnrichedEquivalence_joyal_iff_exists_extension`).

All declarations are scoped under `HigherToposTheory.JoyalExcellentModelCategory` with no
global instances installed.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.MarkedSSet
  HigherToposTheory.MarkedCartesianExcellentModel
open LeanFormalizations.Quasicategories
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.JoyalExcellentModelCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Reverse change-of-base transfer of the invertibility hypothesis -/

section ReverseChangeOfBaseTransfer

universe w u u'

attribute [local instance] enrichedCategory

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W]
  [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] (a : F ⊣ G)
  [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]

omit [HasInitial V] [HasInitial W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal] in
/-- Change of base along a monoidal left Quillen functor preserves enriched cofibrations
directly via the cell right lifting characterization `enrichedCells_rlp_iff`. -/
private lemma enrichedCofibrations_changeBase (h : IsQuillenAdjunction a)
    {C D : EnrichedCat.{w, u, w} V} {f : C ⟶ D} (hf : enrichedCofibrations V f) :
    enrichedCofibrations W ((changeBase.{w, u, u', w} F).map f) := by
  let _ := a.rightAdjointLaxMonoidal
  intro P Q g hg
  apply ((changeBaseAdjunction.{w, u, u', w} a).hasLiftingProperty_iff f g).2
  apply hf
  rw [enrichedCells_rlp_iff] at hg ⊢
  refine ⟨hg.1, fun x y ↦ ?_⟩
  change trivialFibrations V (G.map (g.map x y))
  rw [← cofibrations_rlp]
  intro A B k hk
  apply (a.hasLiftingProperty_iff k (g.map x y)).1
  have hl := hg.2 x y
  rw [← cofibrations_rlp] at hl
  exact hl _ (h.map_cofibration k hk)

/-- The localized change-of-base comparison functor maps the classified edge of `f` to the
classified edge of `(changeBaseWalkingArrowIso F).inv ≫ (changeBase F).map f`. -/
private lemma homotopyChangeBase_map_localizedClassifiedEdge
    (h : IsQuillenAdjunction a) (hcofV : ∀ X : V, IsCofibrant X)
    {C : EnrichedCat.{w, u, w} V} (f : walkingArrow (𝟙_ V) ⟶ C) :
    letI : PreservesColimit (Functor.empty.{0} V) F :=
      a.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
    (homotopyChangeBase h hcofV C).map (localizedClassifiedEdge f) =
      localizedClassifiedEdge ((changeBaseWalkingArrowIso.{w, u, u'} F).inv ≫ (changeBase F).map f) := by
  let _ : PreservesColimit (Functor.empty.{0} V) F :=
    a.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  let L_V := homotopyBase V
  let L_W := homotopyBase W
  let H := localizedChangeBase h hcofV
  let e := localizedChangeBaseIso h hcofV
  let x : C := f.obj WalkingArrow.Obj.source
  let y : C := f.obj WalkingArrow.Obj.target
  let α : 𝟙_ V ⟶ (x ⟶[V] y) := f.map WalkingArrow.Obj.source WalkingArrow.Obj.target
  change ForgetEnrichment.homOf (localizedBase W)
      (X := (show TransportEnrichment L_W (TransportEnrichment F C) from x))
      (Y := (show TransportEnrichment L_W (TransportEnrichment F C) from y))
      (((ε H ≫ H.map (ε L_V ≫ L_V.map α)) ≫ e.hom.app (x ⟶[V] y)) ≫ 𝟙 _) =
    ForgetEnrichment.homOf (localizedBase W)
      (X := (show TransportEnrichment L_W (TransportEnrichment F C) from x))
      (Y := (show TransportEnrichment L_W (TransportEnrichment F C) from y))
      (ε L_W ≫ L_W.map (ε F ≫ F.map α))
  congr 1
  rw [Category.comp_id, H.map_comp, Category.assoc, Category.assoc]
  have hnat : H.map (L_V.map α) ≫ e.hom.app (x ⟶[V] y) =
      e.hom.app (𝟙_ V) ≫ L_W.map (F.map α) := e.hom.naturality α
  have hunit : (ε H ≫ H.map (ε L_V)) ≫ e.hom.app (𝟙_ V) = ε L_W ≫ L_W.map (ε F) :=
    NatTrans.IsMonoidal.unit (τ := e.hom)
  rw [hnat, ← Category.assoc, ← Category.assoc, hunit, Category.assoc, ← L_W.map_comp]

/-- **HTT Remark A.3.2.21**: a monoidal left Quillen equivalence reflects the invertibility
hypothesis from the target to the source. -/
theorem invertibilityHypothesis_of_monoidalLeftQuillenEquivalence
    (h : IsQuillenAdjunction a) (he : h.WeakEquivalenceCriterion)
    (hcofV : ∀ X : V, IsCofibrant X) (hW : InvertibilityHypothesis W) :
    InvertibilityHypothesis V := by
  let _ := a.rightAdjointLaxMonoidal
  let _ : PreservesColimit (Functor.empty.{0} V) F :=
    a.leftAdjoint_preservesColimits.preservesColimitsOfShape.preservesColimit
  let _ : (changeBase.{w, u, u', w} F).IsLeftAdjoint :=
    (changeBaseAdjunction.{w, u, u', w} a).isLeftAdjoint
  intro C f hf hEq P hPush j sq
  have sqF : IsPushout ((changeBase F).map (walkingArrowToIsomorphism V))
      ((changeBase F).map f) ((changeBase F).map hPush) ((changeBase F).map j) :=
    sq.map (changeBase F)
  let eArrow := changeBaseWalkingArrowIso.{w, u, u'} F
  let eIso := changeBaseWalkingIsomorphismIso.{w, u, u'} F
  let f' : walkingArrow (𝟙_ W) ⟶ (changeBase F).obj C := eArrow.inv ≫ (changeBase F).map f
  have sq' : IsPushout (walkingArrowToIsomorphism W) f'
      (eIso.inv ≫ (changeBase F).map hPush) ((changeBase F).map j) :=
    sqF.of_iso eArrow eIso (Iso.refl _) (Iso.refl _)
      ((Iso.inv_comp_eq eArrow).1
        (changeBaseWalkingArrowIso_inv_comp_walkingArrowToIsomorphism.{w, u, u'} F))
      (by simp [f', eArrow]) (by simp [eIso]) (by simp)
  have hf' : enrichedCofibrations W f' := by
    unfold enrichedCofibrations
    exact (enrichedCells W).rlp.llp.comp_mem _ _
      ((enrichedCells W).rlp.llp.of_isIso eArrow.inv)
      (enrichedCofibrations_changeBase a h hf)
  have hEq' : IsEnrichedEquivalence (homotopyBase W)
      (f'.map WalkingArrow.Obj.source WalkingArrow.Obj.target) := by
    rw [isEnrichedEquivalence_iff_localizedClassifiedEdge]
    rw [← homotopyChangeBase_map_localizedClassifiedEdge a h hcofV f]
    have : IsIso (localizedClassifiedEdge f) := hEq
    exact (homotopyChangeBase h hcofV C).map_isIso _
  exact enrichedWeakEquivalence_of_changeBase h hcofV he (hW f' hf' hEq' _ _ sq')

end ReverseChangeOfBaseTransfer

/-! ### Section 2: The Joyal model structure is an excellent model category (HTT Example A.3.2.23) -/

section JoyalExcellent

universe u

/-- Axiom (A3) for the Joyal model structure: categorical equivalences are stable under
small filtered colimits. -/
theorem isStableUnderFilteredColimits_weakEquivalences_joyal :
    letI := joyalModelCategory.{u}
    (weakEquivalences SSet.{u}).IsStableUnderFilteredColimits.{u, u} := by
  let _ := joyalModelCategory.{u}
  rw [joyalModelCategory_classes.{u}.2.1]
  exact isPerfectMorphismClass_categoricalEquivalences.{u}.isStableUnderFilteredColimits

/-- Every simplicial set is cofibrant in the Joyal model structure. -/
theorem allCofibrant_joyal (X : SSet.{u}) :
    letI := joyalModelCategory.{u}
    IsCofibrant X := by
  let _ := joyalModelCategory.{u}
  rw [isCofibrant_iff, cofibration_iff, joyalModelCategory_classes.{u}.1]
  exact inferInstance

/-- Axiom (A4) for the Joyal model structure: the Cartesian product is a left Quillen
bifunctor. -/
theorem isLeftQuillenBifunctor_tensor_joyal :
    letI := joyalModelCategory.{u}
    IsLeftQuillenBifunctor (curriedTensor SSet.{u}) := by
  let _ := joyalModelCategory.{u}
  exact ⟨preservesColimits_tensorLeft_sset, preservesColimits_tensorRight_sset,
    fun _ _ _ _ _ _ P ↦ MarkedSSet.joyal_cartesian_pushoutProduct P⟩

/-- Categorical equivalences are stable under Cartesian products with any simplicial set. -/
theorem isMonoidal_weakEquivalences_joyal :
    letI := joyalModelCategory.{u}
    (weakEquivalences SSet.{u}).IsMonoidal := by
  let _ := joyalModelCategory.{u}
  let _ := preservesColimits_tensorLeft_sset.{u}
  let _ := preservesColimits_tensorRight_sset.{u}
  have hQ := isLeftQuillenBifunctor_tensor_joyal.{u}
  exact weakEquivalences_isMonoidal_of_pushoutProduct allCofibrant_joyal
    (fun P Q hP hQ' hw ↦ (weakEquivalence_iff _).2
      ((hQ.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').2 (.inl hw)).2)
    (fun P Q hP hQ' hw ↦ (weakEquivalence_iff _).2
      ((hQ.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ').2 (.inr hw)).2)

/-- Minimal marking `flat : SSet.{u} ⥤ MarkedSSet.{u}` (`X ↦ X♭`) is strong monoidal for the
Cartesian monoidal structures, with underlying structure maps equal to identities. -/
@[expose, instance_reducible]
def flatMonoidal : flat.{u}.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom :=
            { hom := 𝟙 (𝟙_ SSet.{u})
              map_mem := fun {e} _ ↦ by
                refine ⟨(CartesianMonoidalCategory.isTerminalTensorUnit.from Δ[0]).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm 0), ?_⟩
                exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _ }
          inv := flatToSharp.app (𝟙_ SSet.{u})
          hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
          inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _) }
      μIso := fun X Y ↦ (flatTensorIso X Y).symm
      μIso_hom_natural_left := fun f Y ↦ MarkedSSet.hom_ext (by
        change 𝟙 _ ≫ (f ▷ Y) = (f ▷ Y) ≫ 𝟙 _
        simp)
      μIso_hom_natural_right := fun X g ↦ MarkedSSet.hom_ext (by
        change 𝟙 _ ≫ (X ◁ g) = (X ◁ g) ≫ 𝟙 _
        simp)
      associativity := fun X Y Z ↦ MarkedSSet.hom_ext (by
        change (𝟙 _ ▷ Z) ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ (X ◁ 𝟙 _) ≫ 𝟙 _
        simp)
      left_unitality := fun X ↦ MarkedSSet.hom_ext (by
        change (λ_ X).hom = (𝟙 _ ▷ X) ≫ 𝟙 _ ≫ (λ_ X).hom
        simp)
      right_unitality := fun X ↦ MarkedSSet.hom_ext (by
        change (ρ_ X).hom = (X ◁ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp) }

/-- `flat : SSet.{u} ⥤ MarkedSSet.{u}` is a left Quillen functor from `joyalModelCategory`
to `MarkedCartesianExcellentModel.absoluteCartesianModelCategory`. -/
theorem isQuillenAdjunction_flat :
    @IsQuillenAdjunction SSet.{u} MarkedSSet.{u} _ _
      joyalModelCategory.{u} absoluteCartesianModelCategory.{u} _ _
      flatAdjunction.{u} := by
  let _ := joyalModelCategory.{u}
  let _ := absoluteCartesianModelCategory.{u}
  refine ⟨fun X Y f hf ↦ ?_, fun X Y f hf ↦ ?_⟩
  · rw [joyalModelCategory_classes.{u}.1] at hf
    rw [absoluteCartesianModelCategory_cofibrations.{u}, MarkedSSet.cofibrations_iff]
    exact hf
  · rw [trivialCofibrations, joyalModelCategory_classes.{u}.1,
      joyalModelCategory_classes.{u}.2.1] at hf
    rw [trivialCofibrations, absoluteCartesianModelCategory_cofibrations.{u},
      absoluteCartesianModelCategory_weakEquivalences.{u}]
    exact ⟨(MarkedSSet.cofibrations_iff _).2 hf.1, absoluteCartesianEquivalences_flat_map f hf.2⟩

private lemma isFibrant_absoluteCartesian_iff (A : MarkedSSet.{u}) :
    letI := absoluteCartesianModelCategory.{u}
    IsFibrant A ↔ A.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ A.obj,
        e ∈ A.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  have hF₁ : (letI := absoluteCartesianModelCategory.{u}; fibrations MarkedSSet.{u}) =
      (MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences.{u}).rlp := by
    let _ := absoluteCartesianModelCategory.{u}
    rw [← trivialCofibrations_rlp, trivialCofibrations,
      absoluteCartesianModelCategory_cofibrations.{u},
      absoluteCartesianModelCategory_weakEquivalences.{u}]
  obtain ⟨M₀, _, _, hF₀, hFib₀, _⟩ := exists_absoluteMarkedModelCategory.{u}
  have hFibEq : (letI := absoluteCartesianModelCategory.{u}; fibrations MarkedSSet.{u}) =
      (letI := M₀; fibrations MarkedSSet.{u}) := hF₁.trans hF₀.symm
  have hEq : (letI := absoluteCartesianModelCategory.{u}; IsFibrant A) ↔
      (letI := M₀; IsFibrant A) := by
    have h₁ : (letI := absoluteCartesianModelCategory.{u}; IsFibrant A) ↔
        (letI := absoluteCartesianModelCategory.{u}; fibrations MarkedSSet.{u} (terminal.from A)) := by
      let _ := absoluteCartesianModelCategory.{u}
      rw [isFibrant_iff, fibration_iff]
    have h₂ : (letI := M₀; IsFibrant A) ↔
        (letI := M₀; fibrations MarkedSSet.{u} (terminal.from A)) := by
      let _ := M₀
      rw [isFibrant_iff, fibration_iff]
    rw [h₁, h₂, hFibEq]
  exact hEq.trans (hFib₀ A)

private lemma kanComplex_stdSimplex_zero : (Δ[0] : SSet.{u}).KanComplex := by
  let _ := kanQuillenModelCategory.{u}
  exact (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u})) stdSimplex.isTerminalObj₀).2 inferInstance

/-- `flat : SSet.{u} ⥤ MarkedSSet.{u}` is a Quillen equivalence from `joyalModelCategory`
to `MarkedCartesianExcellentModel.absoluteCartesianModelCategory`
(HTT Proposition 3.1.5.3 over `Δ[0]`). -/
theorem flat_weakEquivalenceCriterion :
    letI := joyalModelCategory.{u}
    letI := absoluteCartesianModelCategory.{u}
    isQuillenAdjunction_flat.{u}.WeakEquivalenceCriterion := by
  let _ := joyalModelCategory.{u}
  let _ := absoluteCartesianModelCategory.{u}
  let _ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_stdSimplex_zero.{u}
  intro X Y _ hY f
  obtain ⟨hQ, hMark⟩ := (isFibrant_absoluteCartesian_iff Y).1 hY
  let p : Y.obj ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from Y.obj
  have hp : IsCartesianFibration p := isCartesianFibration_toPoint Y.obj
  have hYEq : Y = natural p hp := by
    obtain ⟨obj, marked, cm⟩ := Y
    have hm : marked = {e | IsCartesianEdge p e} := Set.ext fun e ↦ by
      refine (hMark e).trans ?_
      change Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct ↔ IsCartesianEdge p e
      let a := Edge.mk' (SSet.yonedaEquiv e)
      have ha : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
      conv_rhs => rw [← ha]
      rw [isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀ a,
        isIso_homMk_iff_nonempty_invStruct a]
    change MarkedSSet.mk obj marked cm = MarkedSSet.mk obj {e | IsCartesianEdge p e} _
    simpa only [MarkedSSet.mk.injEq, heq_eq_eq, true_and] using hm
  let X' : Over (Δ[0] : SSet.{u}) := Over.mk (stdSimplex.isTerminalObj₀.from X)
  let f' : X' ⟶ Over.mk p := Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let N := MarkedSSetOver.mk (natural p hp) p
  let isoY : N ⟶ overPointFunctor.obj Y :=
    Over.homMk (eqToHom hYEq.symm) (isTerminalSharpPoint.hom_ext _ _)
  have hMate : overPointFunctor.map ((flatAdjunction.homEquiv X Y).symm f) =
      ((flatOverAdjunction (Δ[0] : SSet.{u})).homEquiv X' N).symm f' ≫ isoY := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have hEqHom : (eqToHom hYEq.symm).hom = 𝟙 Y.obj := by
      change forget.map (eqToHom hYEq.symm) = _
      rw [eqToHom_map]
      rfl
    let fObj : X ⟶ Y.obj := f
    change fObj = fObj ≫ (eqToHom hYEq.symm).hom
    rw [hEqHom, Category.comp_id]
  have hIso : IsCartesianEquivalence isoY := by
    have : IsIso isoY :=
      ⟨⟨Over.homMk (eqToHom hYEq) (isTerminalSharpPoint.hom_ext _ _),
        Over.OverMorphism.ext (by simp [isoY]), Over.OverMorphism.ext (by simp [isoY])⟩⟩
    exact isCartesianEquivalence_of_isIso isoY
  have hRef := flatOver_mate_iff_of_natural hp f'
  change WeakEquivalence f ↔ WeakEquivalence ((flatAdjunction.homEquiv X Y).symm f)
  rw [weakEquivalence_iff, joyalModelCategory_classes.{u}.2.1,
    weakEquivalence_iff, absoluteCartesianModelCategory_weakEquivalences.{u}]
  change categoricalEquivalences f ↔
    IsCartesianEquivalence (overPointFunctor.map ((flatAdjunction.homEquiv X Y).symm f))
  rw [hMate]
  exact ⟨fun hf ↦ (cartesianEquivalences (Δ[0] : SSet.{u})).comp_mem _ _ (hRef.2 hf) hIso,
    fun hf ↦ hRef.1 ((cartesianEquivalences (Δ[0] : SSet.{u})).of_postcomp _ _ hIso hf)⟩

/-- **HTT Example A.3.2.23** (invertibility hypothesis): `SSet.{u}` with the Joyal model
structure satisfies the invertibility hypothesis. -/
theorem invertibilityHypothesis_joyal :
    letI := joyalModelCategory.{u}
    letI := isMonoidal_weakEquivalences_joyal.{u}
    letI := preservesColimits_tensorLeft_sset.{u}
    letI := preservesColimits_tensorRight_sset.{u}
    InvertibilityHypothesis SSet.{u} := by
  let _ : flat.{u}.Monoidal := flatMonoidal.{u}
  let _ := absoluteCartesianModelCategory.{u}
  let _ : (weakEquivalences MarkedSSet.{u}).IsMonoidal :=
    isMonoidal_weakEquivalences_markedCartesian
      absoluteCartesianModelCategory_cofibrations.{u}
      absoluteCartesianModelCategory_weakEquivalences.{u}
  exact @invertibilityHypothesis_of_monoidalLeftQuillenEquivalence SSet.{u} MarkedSSet.{u}
    _ _ _ _ _ _ _ _ _ _ flat.{u} forget.{u} flatMonoidal.{u} flatAdjunction.{u}
    joyalModelCategory.{u} absoluteCartesianModelCategory.{u}
    isMonoidal_weakEquivalences_joyal.{u} inferInstance
    isQuillenAdjunction_flat.{u} flat_weakEquivalenceCriterion.{u}
    allCofibrant_joyal.{u}
    (invertibilityHypothesis_markedCartesian
      absoluteCartesianModelCategory_cofibrations.{u}
      absoluteCartesianModelCategory_weakEquivalences.{u})

/-- **HTT Example A.3.2.23**: the category of simplicial sets endowed with the Joyal model
structure and the Cartesian product is an excellent model category. -/
theorem isExcellentModelCategory_joyal :
    letI := joyalModelCategory.{u}
    IsExcellentModelCategory SSet.{u} := by
  let _ := joyalModelCategory.{u}
  let _ := isMonoidal_weakEquivalences_joyal.{u}
  let _ := preservesColimits_tensorLeft_sset.{u}
  let _ := preservesColimits_tensorRight_sset.{u}
  have hCofGen : HomotopicalAlgebra.cofibrations SSet.{u} =
      weakSaturation.{u} SSet.modelCategoryQuillen.I.{u} := by
    obtain ⟨M, _, _, hC, _, _, hI, _⟩ := exists_joyalModelCategory.{u}
    exact joyalModelCategory_classes.{u}.1.trans (hC.symm.trans hI)
  have hTrivGen : ∃ (J : MorphismProperty SSet.{u}) (_ : IsSmall.{u} J),
      trivialCofibrations SSet.{u} = weakSaturation.{u} J := by
    obtain ⟨M, _, _, hC, hW, _, _, J, hSmall, hJ⟩ := exists_joyalModelCategory.{u}
    refine ⟨J, hSmall, ?_⟩
    rw [trivialCofibrations, joyalModelCategory_classes.{u}.1, joyalModelCategory_classes.{u}.2.1]
    exact (congrArg₂ (· ⊓ ·) hC.symm hW.symm).trans hJ
  refine
    { isLocallyPresentable := exists_joyalModelCategory.{u}.choose_spec.2.1
      exists_cofibrationGenerators :=
        ⟨SSet.modelCategoryQuillen.I.{u}, isSmall_ofHoms _, hCofGen⟩
      exists_trivialCofibrationGenerators := hTrivGen
      monomorphisms_le_cofibrations := joyalModelCategory_classes.{u}.1.ge
      cofibrations_isStableUnderProducts := fun K ↦ by
        rw [joyalModelCategory_classes.{u}.1]
        exact isStableUnderProductsOfShape_monomorphisms K
      weakEquivalences_isStableUnderFilteredColimits :=
        isStableUnderFilteredColimits_weakEquivalences_joyal.{u}
      isLeftQuillenBifunctor_tensor := isLeftQuillenBifunctor_tensor_joyal.{u}
      allCofibrant := allCofibrant_joyal.{u}
      invertibility := ⟨isMonoidal_weakEquivalences_joyal.{u},
        fun X ↦ inferInstance, fun X ↦ inferInstance, invertibilityHypothesis_joyal.{u}⟩ }

/-! ### Section 3: Consequences for Joyal-enriched categories -/

/-- HTT Proposition A.3.2.4 specialized to the Joyal model structure: the category of small
simplicially enriched categories carries a left proper combinatorial model structure whose
weak equivalences are the Joyal-enriched equivalences, satisfying `EnrichedInvertibility`. -/
theorem exists_joyalEnrichedModel :
    letI := joyalModelCategory.{u}
    letI := isMonoidal_weakEquivalences_joyal.{u}
    letI := preservesColimits_tensorLeft_sset.{u}
    letI := preservesColimits_tensorRight_sset.{u}
    letI := enrichedCategory.{u, u, u + 1} SSet.{u}
    ∃ M : ModelCategory (EnrichedCat.{u, u + 1, u} SSet.{u}), letI := M
      HomotopicalAlgebra.cofibrations (EnrichedCat.{u, u + 1, u} SSet.{u}) =
        enrichedCofibrations SSet.{u} ∧
      weakEquivalences (EnrichedCat.{u, u + 1, u} SSet.{u}) =
        enrichedWeakEquivalences SSet.{u} ∧
      IsLeftProper (EnrichedCat.{u, u + 1, u} SSet.{u}) ∧
      (∃ (J : MorphismProperty (EnrichedCat.{u, u + 1, u} SSet.{u})) (_ : IsSmall.{u} J),
        trivialCofibrations _ = weakSaturation.{u} J) ∧
      EnrichedInvertibility (V := SSet.{u}) := by
  let _ := joyalModelCategory.{u}
  let _ := isMonoidal_weakEquivalences_joyal.{u}
  let _ := preservesColimits_tensorLeft_sset.{u}
  let _ := preservesColimits_tensorRight_sset.{u}
  exact isExcellentModelCategory_joyal.{u}.exists_enrichedModel

/-- The chosen model structure on small Joyal-enriched categories from
`isExcellentModelCategory_joyal`. -/
@[expose, instance_reducible]
def joyalEnrichedModel :
    letI := enrichedCategory.{u, u, u + 1} SSet.{u}
    ModelCategory (EnrichedCat.{u, u + 1, u} SSet.{u}) :=
  letI := joyalModelCategory.{u}
  letI := isMonoidal_weakEquivalences_joyal.{u}
  letI := preservesColimits_tensorLeft_sset.{u}
  letI := preservesColimits_tensorRight_sset.{u}
  isExcellentModelCategory_joyal.{u}.enrichedModel

/-- Every fibrant Joyal-enriched category is locally fibrant, i.e., all of its mapping
simplicial sets are quasicategories. -/
theorem quasicategory_hom_of_isFibrant_joyal (C : EnrichedCat.{u, u + 1, u} SSet.{u})
    (hC : letI := enrichedCategory.{u, u, u + 1} SSet.{u};
      letI := joyalEnrichedModel.{u}; IsFibrant C)
    (x y : C) : (x ⟶[SSet.{u}] y).Quasicategory := by
  let _ := joyalModelCategory.{u}
  let _ := isMonoidal_weakEquivalences_joyal.{u}
  let _ := preservesColimits_tensorLeft_sset.{u}
  let _ := preservesColimits_tensorRight_sset.{u}
  have hFib : IsFibrant (x ⟶[SSet.{u}] y) :=
    isExcellentModelCategory_joyal.{u}.isLocallyFibrant_of_isFibrant C hC x y
  rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.{u}.2.2] at hFib
  exact (SSet.quasicategory_iff_categoricalFibrations_terminal_from _).2 hFib

/-- HTT Lemma A.3.5.3 specialized to Joyal-enriched categories: an arrow in a fibrant
Joyal-enriched category is an equivalence in its homotopy category if and only if it extends
to any cofibrant replacement of the walking isomorphism. -/
theorem isEnrichedEquivalence_joyal_iff_exists_extension :
    letI := joyalModelCategory.{u}
    letI := isMonoidal_weakEquivalences_joyal.{u}
    letI := preservesColimits_tensorLeft_sset.{u}
    letI := preservesColimits_tensorRight_sset.{u}
    letI := enrichedCategory.{u, u, u + 1} SSet.{u}
    letI := joyalEnrichedModel.{u}
    ∀ {E C : EnrichedCat.{u, u + 1, u} SSet.{u}} (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{u}) (_ : i ≫ e = walkingArrowToIsomorphism SSet.{u})
      [Cofibration i] [WeakEquivalence e] [IsFibrant C] (f : walkingArrow (𝟙_ SSet.{u}) ⟶ C),
      IsEnrichedEquivalence (homotopyBase SSet.{u})
        (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) ↔ ∃ j : E ⟶ C, i ≫ j = f := by
  let _ := joyalModelCategory.{u}
  let _ := isMonoidal_weakEquivalences_joyal.{u}
  let _ := preservesColimits_tensorLeft_sset.{u}
  let _ := preservesColimits_tensorRight_sset.{u}
  intro E C i e he _ _ _ f
  exact isExcellentModelCategory_joyal.{u}.isEnrichedEquivalence_iff_exists_extension i e he f

end JoyalExcellent

end

end HigherToposTheory.JoyalExcellentModelCategory
