module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import LeanFormalizations.Quasicategories.EnrichedJoinExtension
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import all HigherToposTheory.Chapter3.MarkedPresentability

/-!
# Small objects and homs of the absolute marked model for Cat∞

The model lives on marked simplicial sets in universe `u`. Its bifibrant
objects are exactly naturally marked small quasicategories. The hom comparison
uses the same universe lift as the Book's `catInfinity.{u}`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
  MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CatInfinityMarkedModel

open MarkedSSet

/-- The naturally marked model object of a small quasicategory, before
lifting the hom simplices to the ambient universe. -/
noncomputable def markedValue (C : SmallQuasicategory.{u}) : MarkedSSet.{u} :=
  letI : C.1.Quasicategory := C.2
  (naturalOverPoint C.1).left

private theorem markedValue_marking (C : SmallQuasicategory.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ C.1) :
    e ∈ (markedValue C).marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
  let : C.1.Quasicategory := C.2
  exact mem_natural_iff_invStruct_terminal _ (isCartesianFibration_toPoint C.1)
    stdSimplex.isTerminalObj₀ e

section Model

variable [ModelCategory MarkedSSet.{u}]

/-- All objects of the absolute marked model are cofibrant. -/
theorem allCofibrant
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (X : MarkedSSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hC, cofibrations_iff]
  exact (initialIsInitial.isInitialObj MarkedSSet.forget).mono_from _

variable (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)

include hF in
/-- Natural marking gives a fibrant object of the absolute marked model. -/
theorem isFibrant_markedValue (C : SmallQuasicategory.{u}) : IsFibrant (markedValue C) :=
  (hF _).2 ⟨C.2, markedValue_marking C⟩

set_option backward.isDefEq.respectTransparency false in
include hF in
/-- The bijection is on the actual bifibrant objects of the fixed small model. -/
noncomputable def bifibrantObjectEquiv
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations) :
    SmallQuasicategory.{u} ≃ BifibrantObject MarkedSSet.{u} where
  toFun C := ⟨markedValue C, allCofibrant hC _, isFibrant_markedValue hF C⟩
  invFun X := ⟨X.obj.obj, ((hF X.obj).1 X.property.2).1⟩
  left_inv _ := rfl
  right_inv X := by
    apply ObjectProperty.FullSubcategory.ext
    let C : SmallQuasicategory.{u} := ⟨X.obj.obj, ((hF X.obj).1 X.property.2).1⟩
    have h : (markedValue C).marked = X.obj.marked := Set.ext fun e ↦
      (markedValue_marking C e).trans (((hF X.obj).1 X.property.2).2 e).symm
    change markedValue C = X.obj
    rw [MarkedSSet.mk.injEq]
    exact ⟨rfl, heq_of_eq h⟩

end Model

private noncomputable def smallHomInclusion (C D : SmallQuasicategory.{u}) :
    (MarkedSSet.sharpMap (markedValue C) (markedValue D) : SSet.{u}) ⟶ (ihom C.1).obj D.1 :=
  (MarkedSSet.sharpMap (markedValue C) (markedValue D)).ι ≫ (ihomSubcomplex (markedValue C) (markedValue D)).ι

private theorem smallHomInclusion_range (C D : SmallQuasicategory.{u}) :
    Subcomplex.range (smallHomInclusion C D) = equivalenceCore ((ihom C.1).obj D.1) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let X := naturalOverPoint C.1
  let Y := naturalOverPoint D.1
  have hcore : sharpMapOver X Y = equivalenceCore (flatMapOver X Y : SSet.{u}) :=
    sharpMapOver_natural_eq_equivalenceCore X (isCartesianFibration_toPoint D.1)
  have hpre := sharpMapOver_eq_preimage X Y
  have htop := flatMapOver_eq_top_of_isTerminal stdSimplex.isTerminalObj₀ X Y
  let e := flatMapOverPointIso C.1 D.1
  have he := flatMapOverPointIso_hom C.1 D.1
  ext n τ
  constructor
  · rintro ⟨σ, rfl⟩
    let ρ : (flatMapOver X Y : SSet.{u}).obj n := ⟨σ.1, by rw [htop]; trivial⟩
    have hρ : ρ ∈ (sharpMapOver X Y).obj n := by
      rw [hpre]
      exact σ.2
    rw [hcore] at hρ
    have hm := ((equivalenceCoreMap e.hom).app n ⟨ρ, hρ⟩).2
    change e.hom.app n ρ ∈ _ at hm
    rw [he] at hm
    exact hm
  · intro hτ
    have hρ := ((equivalenceCoreMap e.inv).app n ⟨τ, hτ⟩).2
    change e.inv.app n τ ∈ _ at hρ
    rw [← hcore, hpre] at hρ
    refine ⟨⟨_, hρ⟩, ?_⟩
    have hh := congrArg (fun g ↦ g.app n τ) e.inv_hom_id
    rw [he] at hh
    exact hh

/-- The absolute marked model's sharp hom on two naturally marked objects is
the core of the ordinary simplicial exponential in their small universe. -/
noncomputable def smallSharpHomIso (C D : SmallQuasicategory.{u}) :
    (MarkedSSet.sharpMap (markedValue C) (markedValue D) : SSet.{u}) ≅
      (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}) := by
  have hi : Mono (smallHomInclusion C D) := by
    unfold smallHomInclusion
    exact @mono_comp _ _ _ _ _
      (MarkedSSet.sharpMap (markedValue C) (markedValue D)).ι
      (Subcomplex.instMonoι _) (ihomSubcomplex (markedValue C) (markedValue D)).ι
      (Subcomplex.instMonoι _)
  exact (asIso (Subcomplex.toRange (smallHomInclusion C D))) ≪≫
    Subcomplex.eqToIso (smallHomInclusion_range C D)

/-- The hom comparison is in the fixed `u + 1` ambient of the Book's Cat∞. -/
noncomputable def homIso (C D : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u + 1}] D) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (MarkedSSet.sharpMap (markedValue C) (markedValue D) : SSet.{u}) :=
  catInfinity.homIsoULiftEquivalenceCore C D ≪≫
    (SSet.uliftFunctor.{u + 1, u}).mapIso (smallSharpHomIso C D).symm

private theorem smallSharpHomIso_hom_ι (C D : SmallQuasicategory.{u}) :
    (smallSharpHomIso C D).hom ≫ (equivalenceCore ((ihom C.1).obj D.1)).ι =
      smallHomInclusion C D := rfl

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private theorem liftExp_id (X : SSet.{u}) :
    Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
      (SSet.uliftFunctor.{u + 1, u}).map (MonoidalClosed.id X) ≫
      simplicialULiftExpComparison.{u, u + 1} X X =
    MonoidalClosed.id ((SSet.uliftFunctor.{u + 1, u}).obj X) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq,
    MonoidalClosed.id_eq, uncurry_curry, MonoidalClosed.id_eq, uncurry_curry,
    Functor.LaxMonoidal.right_unitality]

private theorem liftExp_comp (X Y Z : SSet.{u}) :
    Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) ((ihom X).obj Y) ((ihom Y).obj Z) ≫
      (SSet.uliftFunctor.{u + 1, u}).map (MonoidalClosed.comp X Y Z) ≫
        simplicialULiftExpComparison.{u, u + 1} X Z =
    (simplicialULiftExpComparison.{u, u + 1} X Y ⊗ₘ simplicialULiftExpComparison.{u, u + 1} Y Z) ≫
      MonoidalClosed.comp ((SSet.uliftFunctor.{u + 1, u}).obj X) ((SSet.uliftFunctor.{u + 1, u}).obj Y)
        ((SSet.uliftFunctor.{u + 1, u}).obj Z) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq,
    MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq,
    Functor.map_comp, Functor.map_comp, Functor.LaxMonoidal.associativity_inv_assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc]
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry,
    MonoidalClosed.compTranspose_eq, ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_eq]
  simp only [Functor.id_obj]
  rw [← uncurry_eq, simplicialULiftExpComparison,
    simplicialULiftExpComparison, uncurry_curry, uncurry_curry]

private noncomputable def liftedSmallHomInclusion (C D : SmallQuasicategory.{u}) :
    L.obj (MarkedSSet.sharpMap (markedValue C) (markedValue D) : SSet.{u}) ⟶
      catInfinity.funSpace C D :=
  L.map (smallHomInclusion C D) ≫ simplicialULiftExpComparison.{u, u + 1} C.1 D.1

private theorem homIso_hom_inclusion (C D : SmallQuasicategory.{u}) :
    (homIso C D).hom ≫ liftedSmallHomInclusion C D = catInfinity.homInclusion C D := by
  have h : (smallSharpHomIso C D).inv ≫ smallHomInclusion C D =
      (equivalenceCore ((ihom C.1).obj D.1)).ι := by
    rw [← smallSharpHomIso_hom_ι, Iso.inv_hom_id_assoc]
  rw [homIso, Iso.trans_hom, Functor.mapIso_hom, liftedSmallHomInclusion,
    Category.assoc, ← Category.assoc (L.map _), ← Functor.map_comp]
  change _ ≫ L.map ((smallSharpHomIso C D).inv ≫ smallHomInclusion C D) ≫ _ = _
  rw [h]
  exact catInfinity.homIsoULiftEquivalenceCore_hom_comp C D

private theorem mono_liftedSmallHomInclusion (C D : SmallQuasicategory.{u}) :
    Mono (liftedSmallHomInclusion C D) := by
  have h : liftedSmallHomInclusion C D = (homIso C D).inv ≫ catInfinity.homInclusion C D := by
    rw [← homIso_hom_inclusion, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

section Enriched

variable [ModelCategory MarkedSSet.{u}]
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)

/-- The actual sharp enrichment of the absolute marked model's bifibrant objects,
with hom simplices lifted to the Book's fixed Cat∞ ambient. -/
noncomputable abbrev simplicialModel : SmallSimplicialCategory.{u + 1} :=
  @bifibrantSimplicialCategory.{u, u + 1, u, 0} MarkedSSet.SharpEnrichment.{u}
    _ (inferInstanceAs (ModelCategory MarkedSSet.{u})) _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends a quasicategory to its naturally marked model object.
On homs it lowers the parameterized maps to the small model. -/
noncomputable def comparison : catInfinitySimplicial.{u} ⟶ simplicialModel.{u} where
  obj C := ULift.up.{u} (bifibrantObjectEquiv hF hC C)
  map C D := (homIso C D).hom
  map_id C := by
    let : Mono (liftedSmallHomInclusion C C) := mono_liftedSmallHomInclusion C C
    apply (cancel_mono (liftedSmallHomInclusion C C)).1
    rw [Category.assoc, homIso_hom_inclusion, catInfinity.eId_homInclusion]
    change _ = (Functor.LaxMonoidal.ε L ≫ L.map (eId SSet.{u}
      (show SharpEnrichment from markedValue C))) ≫ liftedSmallHomInclusion C C
    rw [liftedSmallHomInclusion, Category.assoc, ← Category.assoc (L.map _),
      ← Functor.map_comp]
    change _ = Functor.LaxMonoidal.ε L ≫ L.map
      (eId SSet.{u} (show SharpEnrichment from markedValue C) ≫ smallHomInclusion C C) ≫ _
    have h : eId SSet.{u} (show SharpEnrichment from markedValue C) ≫ smallHomInclusion C C =
        MonoidalClosed.id (show SmallQuasicategory.{u} from C).1 :=
      sharpEnrichment_id (markedValue C)
    rw [h, liftExp_id]
  map_comp C D E := by
    let : Mono (liftedSmallHomInclusion C E) := mono_liftedSmallHomInclusion C E
    apply (cancel_mono (liftedSmallHomInclusion C E)).1
    rw [Category.assoc, homIso_hom_inclusion, catInfinity.eComp_homInclusion]
    change _ = ((homIso C D).hom ⊗ₘ (homIso D E).hom) ≫
      (Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u}
        (show SharpEnrichment from markedValue C) (show SharpEnrichment from markedValue D)
        (show SharpEnrichment from markedValue E))) ≫ liftedSmallHomInclusion C E
    rw [liftedSmallHomInclusion, Category.assoc, ← Category.assoc (L.map _), ← Functor.map_comp]
    change _ = ((homIso C D).hom ⊗ₘ (homIso D E).hom) ≫
      Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u}
        (show SharpEnrichment from markedValue C) (show SharpEnrichment from markedValue D)
        (show SharpEnrichment from markedValue E) ≫ smallHomInclusion C E) ≫ _
    have h : eComp SSet.{u} (show SharpEnrichment from markedValue C)
        (show SharpEnrichment from markedValue D) (show SharpEnrichment from markedValue E) ≫
          smallHomInclusion C E =
        (smallHomInclusion C D ⊗ₘ smallHomInclusion D E) ≫
          MonoidalClosed.comp (show SmallQuasicategory.{u} from C).1
            (show SmallQuasicategory.{u} from D).1 (show SmallQuasicategory.{u} from E).1 :=
      sharpEnrichment_comp (markedValue C) (markedValue D) (markedValue E)
    rw [h, Functor.map_comp]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_assoc, liftExp_comp, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    change (catInfinity.homInclusion C D ⊗ₘ catInfinity.homInclusion D E) ≫ _ =
      (((homIso C D).hom ≫ liftedSmallHomInclusion C D) ⊗ₘ
        ((homIso D E).hom ≫ liftedSmallHomInclusion D E)) ≫ _
    rw [homIso_hom_inclusion, homIso_hom_inclusion]

private theorem comparison_obj_bijective :
    Function.Bijective (comparison hC hF).obj := by
  constructor
  · intro C D h
    exact (bifibrantObjectEquiv hF hC).injective (congrArg ULift.down h)
  · intro X
    exact ⟨(bifibrantObjectEquiv hF hC).symm X.down,
      congrArg ULift.up (Equiv.apply_symm_apply _ _)⟩

private theorem comparison_hom_isIso (C D : SmallQuasicategory.{u}) :
    IsIso ((comparison hC hF).map C D) := by
  change IsIso (homIso C D).hom
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- In simplicial universe `u + 1`, the comparison is an isomorphism between
the Book's original Cat∞ and the actual sharp bifibrant coherent nerve of the
small absolute marked model. -/
noncomputable def nerveIso :
    catInfinity.{u} ≅ simplicialNerveFunctor.obj simplicialModel.{u} := by
  let F := comparison hC hF
  have hObj := comparison_obj_bijective hC hF
  have hHom := comparison_hom_isIso hC hF
  have hIso : IsIso (simplicialNerveFunctor.map F) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro g h e
      exact (existsUnique_enrichedFactor F (fun _ _ h ↦ hObj.1 h) hHom
        (g.comp SSet.{u + 1} F) (fun z ↦ ⟨g.obj z, rfl⟩)).unique rfl e.symm
    · intro g
      obtain ⟨f, hf, -⟩ := existsUnique_enrichedFactor F
        (fun _ _ h ↦ hObj.1 h) hHom g (fun z ↦ hObj.2 (g.obj z))
      exact ⟨f, hf⟩
  exact asIso (simplicialNerveFunctor.map F)

end Enriched

/-- Sharp enrichment on the absolute marked category induces the original
ordinary morphisms under evaluation at a point. -/
@[instance_reducible]
noncomputable def sharpEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory SSet.{u} MarkedSSet.SharpEnrichment.{u} := by
  apply TransportEnrichment.enrichedOrdinaryCategory MarkedSSet.{u} markedCoreFunctor.{u}
    (e := sharpHomEquivMarkedCore (𝟙_ SSet.{u}))
  intro Z f
  apply (cancel_mono (markedCore Z).ι).1
  change f.hom = (Functor.LaxMonoidal.ε markedCoreFunctor ≫ markedCoreMap f) ≫ (markedCore Z).ι
  rw [Category.assoc, markedCoreMap_ι, ← Category.assoc, core_unit_ι, Category.id_comp]

private theorem markedCofibrationGenerators_small :
    IsSmall.{u} (cofibrationGenerators : MorphismProperty MarkedSSet.{u}) := by
  let j : Sum ℕ Unit → Arrow MarkedSSet.{u} :=
    Sum.elim (fun n ↦ Arrow.mk (flat.map (SSet.boundary n).ι))
      (fun _ ↦ Arrow.mk (flatToSharp.app Δ[1]))
  have h : cofibrationGenerators = ofHoms (fun i ↦ (j i).hom) := by
    apply le_antisymm
    · rintro _ _ _ (h | h)
      · cases h with
        | mk n => exact ofHoms.mk (Sum.inl n : Sum ℕ Unit)
      · cases h
        exact ofHoms.mk (Sum.inr () : Sum ℕ Unit)
    · rintro _ _ _ ⟨i⟩
      cases i with
      | inl n => exact Or.inl ⟨n⟩
      | inr _ => exact Or.inr ⟨⟩
  rw [h]
  exact isSmall_ofHoms _

/-- The small absolute marked model presents the actual Cat∞. The two small
generating families and local presentability are for the very same model. -/
theorem exists_absoluteModelNerveIso :
    ∃ (M : ModelCategory MarkedSSet.{u}) (G : MorphismProperty MarkedSSet.{u}),
      letI := M
      IsLocallyPresentable.{u} MarkedSSet.{u} ∧
      IsSmall.{u} (cofibrationGenerators : MorphismProperty MarkedSSet.{u}) ∧
      IsSmall.{u} G ∧ cofibrationGenerators.rlp = trivialFibrations MarkedSSet.{u} ∧
      G.rlp = fibrations MarkedSSet.{u} ∧
      Nonempty (catInfinity.{u} ≅ simplicialNerveFunctor.obj simplicialModel.{u}) := by
  obtain ⟨M, hC, _, _, hF, G, hGsmall, hG⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  have hI : cofibrationGenerators.rlp = trivialFibrations MarkedSSet.{u} := by
    rw [← rlp_weakSaturation, weakSaturation_cofibrationGenerators, ← hC, cofibrations_rlp]
  exact ⟨M, G, MarkedSSet.isLocallyPresentable, markedCofibrationGenerators_small,
    hGsmall, hI, hG, ⟨nerveIso hC hF⟩⟩

end HigherToposTheory.CatInfinityMarkedModel
