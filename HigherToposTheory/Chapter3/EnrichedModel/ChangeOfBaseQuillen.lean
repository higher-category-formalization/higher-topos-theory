module

public import HigherToposTheory.Chapter3.EnrichedModel.FullModel
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCancellation
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Change of base for enriched Quillen model categories

The unit and counit for change of enrichment are the original base unit and
counit on every hom object. Both assertions of
[HTT A.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879)
use this adjunction. The generating cofibrations and weak equivalences in
the statements are those of `exists_enrichedModelCategory` (HTT A.3.2.4).
The base hypotheses used in the proof are cofibrancy of all source objects
and existence of the two monoidal weak-equivalence localizations. The latter
follow from the mixed pushout-product hypotheses of A.3.2.4.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HigherToposTheory.EnrichedModel

universe w u u' o v v' v''

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

section Enrichment

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W]

/-- Apply a lax monoidal functor to each enriched hom object. -/
def changeBase (F : V ⥤ W) [F.LaxMonoidal] :
    EnrichedCat.{w,u,o} V ⥤ EnrichedCat.{w,u',o} W where
  obj C := EnrichedCat.of W (TransportEnrichment F C)
  map f := transport F f
  map_id C := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change F.map (𝟙 ((show C from x) ⟶[V] (show C from y))) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, F.map_id]
  map_comp f g := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    change F.map (f.map x y ≫ g.map (f.obj x) (f.obj y)) ≫ 𝟙 _ =
      F.map (f.map x y) ≫ F.map (g.map (f.obj x) (f.obj y))
    rw [Category.comp_id, F.map_comp]

variable {L : V ⥤ W} {R : W ⥤ V} [L.Monoidal] (a : L ⊣ R)

/-- The enriched-category adjunction constructed from the original base adjunction. -/
def changeBaseAdjunction :
    letI := a.rightAdjointLaxMonoidal
    changeBase.{w,u,u',o} L ⊣ changeBase.{w,u',u,o} R := by
  letI := a.rightAdjointLaxMonoidal
  let unit : 𝟭 (EnrichedCat.{w,u,o} V) ⟶ changeBase L ⋙ changeBase R :=
    { app C :=
        { obj := fun x ↦ x
          map := fun x y ↦ a.unit.app (x ⟶[V] y)
          map_id := fun x ↦ by
            change eId V (C := C) x ≫ a.unit.app _ =
              ε R ≫ R.map (ε L ≫ L.map (eId V (C := C) x))
            have h := a.unit.naturality (eId V (C := C) x)
            change eId V (C := C) x ≫ a.unit.app _ =
              a.unit.app _ ≫ R.map (L.map (eId V (C := C) x)) at h
            have hu : a.unit.app (𝟙_ V) = ε R ≫ R.map (ε L) := by
              rw [← a.unit_app_unit_comp_map_η, Category.assoc, ← R.map_comp,
                Functor.Monoidal.η_ε, R.map_id]
              exact (Category.comp_id _).symm
            rw [h, R.map_comp, ← Category.assoc, ← hu]
          map_comp := fun x y z ↦ by
            change eComp V (C := C) x y z ≫ a.unit.app _ =
              (a.unit.app _ ⊗ₘ a.unit.app _) ≫
                μ R _ _ ≫ R.map (μ L _ _ ≫ L.map (eComp V (C := C) x y z))
            have h := a.unit.naturality (eComp V (C := C) x y z)
            change eComp V (C := C) x y z ≫ a.unit.app _ =
              a.unit.app _ ≫ R.map (L.map (eComp V (C := C) x y z)) at h
            rw [h, R.map_comp, ← Category.assoc, ← Category.assoc,
              ← a.unit_app_tensor_comp_map_δ, Category.assoc, Category.assoc, ← R.map_comp_assoc,
              Functor.Monoidal.δ_μ, R.map_id, Category.id_comp] }
      naturality C D f := by
        refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
        change (f.map x y ≫ a.unit.app _) ≫ 𝟙 _ = a.unit.app _ ≫ R.map (L.map (f.map x y))
        rw [Category.comp_id]
        exact a.unit.naturality (f.map x y) }
  let counit : changeBase R ⋙ changeBase L ⟶ 𝟭 (EnrichedCat.{w,u',o} W) :=
    { app C :=
        { obj := fun x ↦ x
          map := fun x y ↦ a.counit.app ((show C from x) ⟶[W] (show C from y))
          map_id := fun x ↦ by
            change (ε L ≫ L.map (ε R ≫ R.map (eId W (C := C) x))) ≫ a.counit.app _ = eId W (C := C) x
            have h := a.counit.naturality (eId W (C := C) x)
            change L.map (R.map (eId W (C := C) x)) ≫ a.counit.app _ =
              a.counit.app _ ≫ eId W (C := C) x at h
            rw [L.map_comp, Category.assoc, Category.assoc, h, ← Category.assoc, Category.assoc,
              a.map_ε_comp_counit_app_unit_assoc, Functor.Monoidal.ε_η_assoc]
          map_comp := fun x y z ↦ by
            change (μ L _ _ ≫ L.map (μ R _ _ ≫ R.map (eComp W (C := C) x y z))) ≫ a.counit.app _ =
              (a.counit.app _ ⊗ₘ a.counit.app _) ≫ eComp W (C := C) x y z
            have h := a.counit.naturality (eComp W (C := C) x y z)
            change L.map (R.map (eComp W (C := C) x y z)) ≫ a.counit.app _ =
              a.counit.app _ ≫ eComp W (C := C) x y z at h
            rw [L.map_comp, Category.assoc, Category.assoc, h, ← Category.assoc, Category.assoc,
              a.map_μ_comp_counit_app_tensor_assoc, Functor.Monoidal.μ_δ_assoc] }
      naturality C D f := by
        refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
        change (L.map (R.map (f.map x y)) ≫ a.counit.app _) ≫ 𝟙 _ = a.counit.app _ ≫ f.map x y
        rw [Category.comp_id]
        exact a.counit.naturality (f.map x y) }
  exact
    { unit := unit
      counit := counit
      left_triangle_components := fun C ↦ by
        refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
        change (L.map (a.unit.app ((show C from x) ⟶[V] (show C from y))) ≫
          a.counit.app _) ≫ 𝟙 _ = 𝟙 _
        rw [Category.comp_id]
        exact a.left_triangle_components _
      right_triangle_components := fun C ↦ by
        refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
        change (a.unit.app _ ≫ R.map (a.counit.app ((show C from x) ⟶[W] (show C from y)))) ≫
          𝟙 _ = 𝟙 _
        rw [Category.comp_id]
        exact a.right_triangle_components _ }

end Enrichment

section Generators

open WalkingArrow (Obj)

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

private theorem map_eq_of_functor_eq {C D : EnrichedCat.{w,u,o} V} {f g : C ⟶ D}
    (h : f = g) (x y : C) :
    f.map x y ≫ eqToHom (by rw [h]) = g.map x y := by
  subst g
  exact Category.comp_id _

private theorem lifts_addObject_of_surjective {C D : EnrichedCat.{w,u,o} V} (f : C ⟶ D)
    (hf : Function.Surjective f.obj) : HasLiftingProperty (addObject V) f where
  sq_hasLift {a b} sq := by
    obtain ⟨x, hx⟩ := hf (b.obj PUnit.unit)
    refine CommSq.HasLift.mk' ⟨selectObject V x, ?_, ?_⟩
    · exact EnrichedFunctor.ext _ (fun p ↦ p.elim) (fun p _ ↦ p.elim)
    · apply EnrichedFunctor.ext _ (fun _ ↦ hx)
      rintro ⟨⟩ ⟨⟩
      have h := b.map_id PUnit.unit
      change 𝟙 _ ≫ b.map PUnit.unit PUnit.unit = eId V (b.obj PUnit.unit) at h
      rw [Category.id_comp] at h
      change (eId V x ≫ f.map x x) ≫ eqToHom _ = b.map PUnit.unit PUnit.unit
      rw [f.map_id, h]
      have transportId {x y : D} (hxy : x = y) :
          eId V x ≫ eqToHom (by rw [hxy]) = eId V y := by
        subst y
        exact Category.comp_id _
      exact transportId hx

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

private theorem lifts_walkingArrow_of_hom {C D : EnrichedCat.{w,u,o} V} (f : C ⟶ D)
    {K L : V} (i : K ⟶ L) (hi : ∀ x y : C, HasLiftingProperty i (f.map x y)) :
    HasLiftingProperty (walkingArrowMap i) f where
  sq_hasLift {a b} sq := by
    let x : C := a.obj Obj.source
    let y : C := a.obj Obj.target
    have hx : f.obj x = b.obj Obj.source :=
      congrArg (fun g : walkingArrow K ⟶ D ↦ g.obj Obj.source) sq.w
    have hy : f.obj y = b.obj Obj.target :=
      congrArg (fun g : walkingArrow K ⟶ D ↦ g.obj Obj.target) sq.w
    let e : (f.obj x ⟶[V] f.obj y) ≅ (b.obj Obj.source ⟶[V] b.obj Obj.target) :=
      eqToIso (by rw [hx, hy])
    let top : K ⟶ (x ⟶[V] y) := a.map Obj.source Obj.target
    let bot : L ⟶ (f.obj x ⟶[V] f.obj y) := b.map Obj.source Obj.target ≫ e.inv
    have h := map_eq_of_functor_eq sq.w Obj.source Obj.target
    change (top ≫ f.map x y) ≫ e.hom = i ≫ b.map Obj.source Obj.target at h
    let baseSq : CommSq top i (f.map x y) bot := ⟨by
      rw [← Category.assoc, ← h, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
    let := hi x y
    let l : walkingArrow L ⟶ C := WalkingArrow.desc L x y baseSq.lift
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · refine WalkingArrow.ext K rfl rfl ?_
      change (i ≫ baseSq.lift) ≫ 𝟙 _ = top
      rw [Category.comp_id, baseSq.fac_left]
    · refine WalkingArrow.ext L hx hy ?_
      change (baseSq.lift ≫ f.map x y) ≫ e.hom = b.map Obj.source Obj.target
      rw [baseSq.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

variable [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  {I : Type w} {A B : I → V} {i : ∀ k, A k ⟶ B k}
  (baseCof : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (enrichedCof : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} A B i)))

include baseCof enrichedCof in
/-- Trivial fibrations for the original enriched cofibration generators. -/
theorem enriched_trivialFibration_iff {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) :
    trivialFibrations (EnrichedCat.{w,u,w} V) f ↔
      Function.Surjective f.obj ∧ ∀ x y : C, trivialFibrations V (f.map x y) := by
  rw [← cofibrations_rlp, enrichedCof, rlp_weakSaturation]
  constructor
  · intro hf
    refine ⟨surjective_of_lifts_addObject V f (hf _ ⟨none⟩), fun x y ↦ ?_⟩
    rw [← cofibrations_rlp, ← baseCof, rlp_weakSaturation]
    intro K L k hk
    obtain ⟨j, hj⟩ := (ofHoms_iff i k).mp hk
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hj.symm) _).1
      (lifts_on_hom_of_lifts_walkingArrow f (i j) (hf _ ⟨some j⟩) x y)
  · rintro ⟨hs, hm⟩ C₀ D₀ g ⟨_ | j⟩
    · exact lifts_addObject_of_surjective f hs
    · refine lifts_walkingArrow_of_hom f (i j) fun x y ↦ ?_
      have h := hm x y
      rw [← cofibrations_rlp, ← baseCof, rlp_weakSaturation] at h
      exact h _ ⟨j⟩

include baseCof enrichedCof in
/-- The walking arrow of a base cofibration is a cofibration of enriched categories. -/
theorem cofibration_walkingArrowMap {X Y : V} (f : X ⟶ Y) [Cofibration f] :
    Cofibration (walkingArrowMap.{w,w,u} f) := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro C D g hg
  refine lifts_walkingArrow_of_hom g f fun x y ↦ ?_
  have h := ((enriched_trivialFibration_iff baseCof enrichedCof g).1 hg).2 x y
  rw [← cofibrations_rlp] at h
  exact h _ (mem_cofibrations f)

end Generators

section Underlying

variable {V : Type u} {W : Type u'} [Category.{v} V] [Category.{v'} W]
  [MonoidalCategory V] [MonoidalCategory W]

section UnderlyingFunctor

variable (F : V ⥤ W) [F.LaxMonoidal] (C : Type o) [EnrichedCategory V C]

open ForgetEnrichment in
/-- The ordinary functor induced by change of base on arrows out of the tensor unit. -/
def underlyingChangeBase :
    ForgetEnrichment V C ⥤ ForgetEnrichment W (TransportEnrichment F C) where
  obj x := ForgetEnrichment.of W (C := TransportEnrichment F C) (ForgetEnrichment.to (C := C) V x)
  map f := homOf W (ε F ≫ F.map (homTo V f))
  map_id x := by
    rw [homTo_id, ← TransportEnrichment.eId_eq, homOf_eId]
  map_comp f g := by
    rw [homTo_comp, F.map_comp, F.map_comp, ← Category.assoc,
      ← left_unitality_inv, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← μ_natural_assoc, ← TransportEnrichment.eComp_eq, ← homOf_comp,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

end UnderlyingFunctor

section FullyFaithful

variable (F : V ⥤ W) [F.Monoidal] (C : Type o) [EnrichedCategory V C]

open ForgetEnrichment in
/-- Full faithfulness on the base gives full faithfulness after change of enrichment. -/
def underlyingChangeBaseFullyFaithful (hF : F.FullyFaithful) :
    (underlyingChangeBase F C).FullyFaithful where
  preimage {x y} f := by
    change 𝟙_ W ⟶ F.obj (ForgetEnrichment.to (C := C) V x ⟶[V]
      ForgetEnrichment.to (C := C) V y) at f
    exact homOf V (hF.preimage (η F ≫ f))
  map_preimage f := by
    change homOf W (ε F ≫ F.map (hF.preimage (η F ≫ homTo W f))) = f
    rw [hF.map_preimage, Functor.Monoidal.ε_η_assoc]
    rfl
  preimage_map f := by
    change homOf V (hF.preimage (η F ≫ ε F ≫ F.map (homTo V f))) = f
    rw [Functor.Monoidal.η_ε_assoc, hF.preimage_map]
    rfl

end FullyFaithful

variable (F : V ⥤ W) [F.LaxMonoidal] (C : Type o) [EnrichedCategory V C]
  {M : Type*} [Category.{v''} M] [MonoidalCategory M]
  (K : W ⥤ M) [K.LaxMonoidal] (H : V ⥤ M) [H.LaxMonoidal]
  (e : F ⋙ K ⟶ H) [e.IsMonoidal]

/-- A monoidal comparison gives its component on each hom after successive base changes. -/
def successiveChangeComparison : EnrichedFunctor M
    (TransportEnrichment K (TransportEnrichment F C)) (TransportEnrichment H C) where
  obj x := x
  map x y := e.app ((show C from x) ⟶[V] (show C from y))
  map_id x := by
    change (ε K ≫ K.map (ε F ≫ F.map (eId V (C := C) x))) ≫ e.app _ =
      ε H ≫ H.map (eId V (C := C) x)
    have h := e.naturality (eId V (C := C) x)
    change K.map (F.map (eId V (C := C) x)) ≫ e.app _ = _ at h
    rw [K.map_comp, Category.assoc, Category.assoc, h, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ H.map (eId V (C := C) x)) (NatTrans.IsMonoidal.unit (τ := e))
  map_comp x y z := by
    change (μ K _ _ ≫ K.map (μ F _ _ ≫ F.map (eComp V (C := C) x y z))) ≫ e.app _ =
      (e.app _ ⊗ₘ e.app _) ≫ μ H _ _ ≫ H.map (eComp V (C := C) x y z)
    have h := e.naturality (eComp V (C := C) x y z)
    change K.map (F.map (eComp V (C := C) x y z)) ≫ e.app _ = _ at h
    rw [K.map_comp, Category.assoc, Category.assoc, h, ← Category.assoc, ← Category.assoc]
    have hm := NatTrans.IsMonoidal.tensor (τ := e) ((show C from x) ⟶[V] (show C from y))
      ((show C from y) ⟶[V] (show C from z))
    change (μ K _ _ ≫ K.map (μ F _ _)) ≫ e.app _ = (e.app _ ⊗ₘ e.app _) ≫ μ H _ _ at hm
    rw [hm, Category.assoc]

variable (K : W ⥤ M) [K.LaxMonoidal]

/-- Associativity of change of enrichment, on the same objects and homs. -/
def transportComp : EnrichedFunctor M (TransportEnrichment (F ⋙ K) C)
    (TransportEnrichment K (TransportEnrichment F C)) where
  obj x := x
  map _ _ := 𝟙 _
  map_id x := by
    change ((ε K ≫ K.map (ε F)) ≫ K.map (F.map (eId V (C := C) x))) ≫ 𝟙 _ =
      ε K ≫ K.map (ε F ≫ F.map (eId V (C := C) x))
    rw [Category.comp_id, Category.assoc, K.map_comp]
  map_comp x y z := by
    change ((μ K _ _ ≫ K.map (μ F _ _)) ≫ K.map (F.map (eComp V (C := C) x y z))) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ K _ _ ≫ K.map (μ F _ _ ≫ F.map (eComp V (C := C) x y z))
    simp only [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc, K.map_comp]

end Underlying

section Localization

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W] [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] {a : F ⊣ G}
  (h : IsQuillenAdjunction a) (hcof : ∀ X : V, IsCofibrant X)

omit [MonoidalCategory V] [(weakEquivalences V).IsMonoidal] [F.Monoidal] in
include h hcof in
/-- The original left Quillen functor inverts base weak equivalences after localization. -/
theorem changeBase_inverts :
    (weakEquivalences V).IsInvertedBy (F ⋙ homotopyBase W) := by
  intro X Y f hf
  change IsIso ((weakEquivalences W).Q.map (F.map f))
  rw [← weakEquivalence_iff_localization_isIso]
  let := hcof X
  let := hcof Y
  let := (weakEquivalence_iff f).2 hf
  exact h.map_cofibrant_weakEquivalence f

/-- The weak-equivalence localization with its canonical localized tensor. -/
noncomputable abbrev localizedModelBase (V : Type*) [Category* V] [MonoidalCategory V]
    [ModelCategory V] [(weakEquivalences V).IsMonoidal] :=
  LocalizedMonoidal (weakEquivalences V).Q (weakEquivalences V) (Iso.refl _)

/-- The ordinary localization of the original monoidal left Quillen functor. -/
noncomputable def localizedChangeBase :
    localizedModelBase V ⥤ localizedModelBase W :=
  Localization.lift (F ⋙ homotopyBase W) (changeBase_inverts h hcof) (homotopyBase V)

noncomputable instance localizedChangeBaseLifting :
    Localization.Lifting (homotopyBase V) (weakEquivalences V) (F ⋙ homotopyBase W)
      (localizedChangeBase h hcof) :=
  Localization.liftingLift _ _ _

noncomputable instance localizedChangeBaseMonoidal : (localizedChangeBase h hcof).Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp (homotopyBase V) (weakEquivalences V)
    (localizedChangeBase h hcof) (F ⋙ homotopyBase W)

/-- The homotopy-base comparison of the original left adjoint. -/
noncomputable def localizedChangeBaseIso :
    homotopyBase V ⋙ localizedChangeBase h hcof ≅ F ⋙ homotopyBase W :=
  Localization.fac (F ⋙ homotopyBase W) (changeBase_inverts h hcof) (homotopyBase V)

instance localizedChangeBaseIsoMonoidal : (localizedChangeBaseIso h hcof).hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal (homotopyBase V) (weakEquivalences V)
    (localizedChangeBase h hcof) (F ⋙ homotopyBase W)

variable (D : EnrichedCat.{w,u,w} V)

/-- Forget-enrichment comparison for the actual localized category on the original objects. -/
noncomputable def homotopyChangeBase :
    ForgetEnrichment (localizedModelBase V) (TransportEnrichment (homotopyBase V) D) ⥤
      ForgetEnrichment (localizedModelBase W)
        (TransportEnrichment (homotopyBase W) (TransportEnrichment F D)) :=
  underlyingChangeBase (localizedChangeBase h hcof) (TransportEnrichment (homotopyBase V) D) ⋙
    (successiveChangeComparison (homotopyBase V) D (localizedChangeBase h hcof)
      (F ⋙ homotopyBase W) (localizedChangeBaseIso h hcof).hom).forget ⋙
    (transportComp F D (homotopyBase W)).forget


include h hcof in
/-- Change of base preserves the two original enriched weak-equivalence conditions. -/
theorem changeBase_enrichedWeakEquivalence {C D : EnrichedCat.{w,u,w} V} {f : C ⟶ D}
    (hf : enrichedWeakEquivalences V f) :
    enrichedWeakEquivalences W ((changeBase F).map f) := by
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · change WeakEquivalence (F.map (f.map x y))
    rw [weakEquivalence_iff_localization_isIso]
    let := hf.1 x y
    exact changeBase_inverts h hcof _ (mem_weakEquivalences _)
  · obtain ⟨x, ⟨e⟩⟩ := hf.2.mem_essImage
      (show ForgetEnrichment (localizedModelBase V) (TransportEnrichment (homotopyBase V) D) from y)
    let T := homotopyChangeBase h hcof D
    let U := (transport (homotopyBase W) ((changeBase F).map f)).forget
    let U₀ := (transport (homotopyBase V) f).forget
    let x' : ForgetEnrichment (localizedModelBase W)
        (TransportEnrichment (homotopyBase W) (TransportEnrichment F C)) := x
    have hx : T.obj (U₀.obj x) = U.obj x' := rfl
    have hy : T.obj (show ForgetEnrichment (localizedModelBase V)
        (TransportEnrichment (homotopyBase V) D) from y) = y := rfl
    exact ⟨x', ⟨(eqToIso hx).symm ≪≫ T.mapIso e ≪≫ eqToIso hy⟩⟩

omit [F.Monoidal] in
/-- A base Quillen equivalence gives an equivalence of the actual localized bases. -/
theorem localizedChangeBase_isEquivalence (he : h.WeakEquivalenceCriterion) :
    (localizedChangeBase h hcof).IsEquivalence := by
  let QV := homotopyBase V
  let QW := homotopyBase W
  have : h.leftDerived.IsEquivalence := h.left_isEquivalence_iff_criterion.2 he
  have (X : V) : IsIso (h.leftComparison.app X) := by
    let := hcof X
    infer_instance
  let e : QV ⋙ h.leftDerived ≅ F ⋙ QW :=
    NatIso.ofComponents (fun X ↦ asIso (h.leftComparison.app X)) (fun f ↦ h.leftComparison.naturality f)
  let : Localization.Lifting QV (weakEquivalences V) (F ⋙ QW) h.leftDerived := ⟨e⟩
  let : Localization.Lifting QV (weakEquivalences V) (F ⋙ QW) (localizedChangeBase h hcof) :=
    localizedChangeBaseLifting h hcof
  exact Functor.isEquivalence_of_iso (Localization.liftNatIso QV (weakEquivalences V)
    (F ⋙ QW) (F ⋙ QW) h.leftDerived (localizedChangeBase h hcof) (Iso.refl _))

include hcof in
/-- Change of base along a base Quillen equivalence reflects enriched weak equivalences. -/
theorem enrichedWeakEquivalence_of_changeBase (he : h.WeakEquivalenceCriterion)
    {C D : EnrichedCat.{w,u,w} V} {f : C ⟶ D}
    (hf : enrichedWeakEquivalences W ((changeBase F).map f)) : enrichedWeakEquivalences V f := by
  let H := localizedChangeBase h hcof
  let := localizedChangeBase_isEquivalence h hcof he
  refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · rw [weakEquivalence_iff_localization_isIso]
    have hh := (weakEquivalence_iff_localization_isIso _).mp (hf.1 x y)
    have : IsIso (H.map ((weakEquivalences V).Q.map (f.map x y))) := by
      let e := localizedChangeBaseIso h hcof
      have hn := e.hom.naturality (f.map x y)
      change H.map ((weakEquivalences V).Q.map (f.map x y)) ≫ e.hom.app _ =
        e.hom.app _ ≫ (weakEquivalences W).Q.map (F.map (f.map x y)) at hn
      have : IsIso (e.hom.app (x ⟶[V] y) ≫
          (weakEquivalences W).Q.map (F.map (f.map x y))) := by
        have : IsIso ((weakEquivalences W).Q.map (F.map (f.map x y))) := hh
        infer_instance
      exact (isIso_comp_right_iff _ (e.hom.app _)).1 (hn.symm ▸ this)
    exact isIso_of_fully_faithful H _
  · let J := successiveChangeComparison (homotopyBase V) D H
      (F ⋙ homotopyBase W) (localizedChangeBaseIso h hcof).hom
    let hh : (homotopyChangeBase h hcof D).FullyFaithful :=
      (underlyingChangeBaseFullyFaithful H (TransportEnrichment (homotopyBase V) D)
        (Functor.FullyFaithful.ofFullyFaithful H)).comp
        ((underlyingFullyFaithful J (fun x y ↦ by
          change IsIso ((localizedChangeBaseIso h hcof).hom.app
            ((show D from x) ⟶[V] (show D from y)))
          infer_instance)).comp
          (underlyingFullyFaithful (transportComp F D (homotopyBase W)) (fun _ _ ↦ by
            change IsIso (𝟙 _)
            infer_instance)))
    obtain ⟨x, ⟨e⟩⟩ := hf.2.mem_essImage
      (show ForgetEnrichment (localizedModelBase W)
        (TransportEnrichment (homotopyBase W) (TransportEnrichment F D)) from y)
    let T := homotopyChangeBase h hcof D
    let U := (transport (homotopyBase W) ((changeBase F).map f)).forget
    let U₀ := (transport (homotopyBase V) f).forget
    let x' : ForgetEnrichment (localizedModelBase V) (TransportEnrichment (homotopyBase V) C) := x
    have hx : T.obj (U₀.obj x') = U.obj x := rfl
    have hy : T.obj y = (show ForgetEnrichment (localizedModelBase W)
        (TransportEnrichment (homotopyBase W) (TransportEnrichment F D)) from y) := rfl
    exact ⟨x', ⟨hh.preimageIso (eqToIso hx ≪≫ e ≪≫ (eqToIso hy).symm)⟩⟩

end Localization

section Model

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{w} W]
  [MonoidalCategory V] [MonoidalCategory W] [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  [HasInitial V] [HasInitial W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)] [ModelCategory (EnrichedCat.{w,u',w} W)]
  {I : Type w} {A B : I → V} {i : ∀ k, A k ⟶ B k}
  {J : Type w} {A' B' : J → W} {j : ∀ k, A' k ⟶ B' k}
  (baseCofV : weakSaturation.{w} (ofHoms i) = cofibrations V)
  (baseCofW : weakSaturation.{w} (ofHoms j) = cofibrations W)
  (catCofV : cofibrations (EnrichedCat.{w,u,w} V) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} A B i)))
  (catCofW : cofibrations (EnrichedCat.{w,u',w} W) =
    weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u'} A' B' j)))
  (catWeakV : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (catWeakW : weakEquivalences (EnrichedCat.{w,u',w} W) = enrichedWeakEquivalences W)
  {F : V ⥤ W} {G : W ⥤ V} [F.Monoidal] {a : F ⊣ G}
  (h : IsQuillenAdjunction a) (hcof : ∀ X : V, IsCofibrant X)

include baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof in
/-- HTT A.3.2.6, first assertion: the actual change-of-enrichment adjunction is Quillen. -/
theorem changeBase_isQuillenAdjunction : IsQuillenAdjunction (changeBaseAdjunction.{w,u,u',w} a) := by
  let := a.rightAdjointLaxMonoidal
  have HC : ∀ ⦃X Y : EnrichedCat.{w,u,w} V⦄ (f : X ⟶ Y),
      cofibrations _ f → cofibrations _ ((changeBase F).map f) := by
    intro X Y f hf
    rw [← trivialFibrations_llp]
    intro P Q g hg
    apply ((changeBaseAdjunction a).hasLiftingProperty_iff f g).2
    apply (show (cofibrations (EnrichedCat.{w,u,w} V)).rlp ((changeBase G).map g) from ?_) f hf
    rw [cofibrations_rlp, enriched_trivialFibration_iff baseCofV catCofV]
    obtain ⟨hs, hm⟩ := (enriched_trivialFibration_iff baseCofW catCofW g).1 hg
    refine ⟨hs, fun x y ↦ ?_⟩
    change trivialFibrations V (G.map (g.map x y))
    rw [← cofibrations_rlp]
    intro R S k hk
    apply (a.hasLiftingProperty_iff k (g.map x y)).1
    have hl := hm x y
    rw [← cofibrations_rlp] at hl
    exact hl _ (h.map_cofibration k hk)
  refine ⟨HC, fun _ _ f hf ↦ ?_⟩
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).1 hf
  refine (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 (HC _ (mem_cofibrations f)), ?_⟩
  apply (weakEquivalence_iff _).2
  rw [catWeakW]
  apply changeBase_enrichedWeakEquivalence h hcof
  exact catWeakV ▸ mem_weakEquivalences f


open WalkingArrow (Obj) in
include baseCofW catCofW catWeakW in
/-- Every actual hom of a fibrant enriched category is fibrant in the base. -/
theorem isFibrant_enrichedHom (D : EnrichedCat.{w,u',w} W) [IsFibrant D] (x y : D) :
    IsFibrant (x ⟶[W] y) := by
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro X Y k hk
  let h₀ := (mem_trivialCofibrations_iff _).1 hk
  let := h₀.1
  have h₁ : trivialCofibrations (EnrichedCat.{w,u',w} W) (walkingArrowMap.{w,w,u'} k) := by
    refine (mem_trivialCofibrations_iff _).2
      ⟨cofibration_walkingArrowMap baseCofW catCofW k, (weakEquivalence_iff _).2 ?_⟩
    rw [catWeakW]
    refine enrichedWeakEquivalences_of_surjective W _ (fun z ↦ ?_) (fun a b ↦ ?_)
    · cases z
      · exact ⟨Obj.source, rfl⟩
      · exact ⟨Obj.target, rfl⟩
    · cases a <;> cases b
      · change WeakEquivalence (𝟙 (𝟙_ W))
        infer_instance
      · exact h₀.2
      · change WeakEquivalence (initial.to (⊥_ W))
        rw [show initial.to (⊥_ W) = 𝟙 _ from initialIsInitial.hom_ext _ _]
        infer_instance
      · change WeakEquivalence (𝟙 (𝟙_ W))
        infer_instance
  have hf := (fibration_iff (terminal.from D)).mp (show Fibration (terminal.from D) from inferInstance)
  rw [← trivialCofibrations_rlp] at hf
  let liftProperty := hf _ h₁
  constructor
  intro a b sq
  let top : walkingArrow.{w,w,u'} X ⟶ D := WalkingArrow.desc X x y a
  let sq' : CommSq top (walkingArrowMap k) (terminal.from D) (terminal.from (walkingArrow Y)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hx : sq'.lift.obj Obj.source = x :=
    congrArg (fun f : walkingArrow X ⟶ D ↦ f.obj Obj.source) sq'.fac_left
  have hy : sq'.lift.obj Obj.target = y :=
    congrArg (fun f : walkingArrow X ⟶ D ↦ f.obj Obj.target) sq'.fac_left
  refine CommSq.HasLift.mk'
    { l := sq'.lift.map Obj.source Obj.target ≫ eqToHom (by rw [hx, hy])
      fac_left := ?_
      fac_right := terminalIsTerminal.hom_ext _ _ }
  exact (Category.assoc _ _ _).symm.trans (map_eq_of_functor_eq sq'.fac_left Obj.source Obj.target)

include baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof in
/-- HTT A.3.2.6, second assertion: a base Quillen equivalence lifts to a Quillen equivalence. -/
theorem changeBase_quillenEquivalence (he : h.WeakEquivalenceCriterion) :
    IsQuillenAdjunction.WeakEquivalenceCriterion
      (changeBase_isQuillenAdjunction baseCofV baseCofW catCofV catCofW catWeakV catWeakW h hcof) := by
  let := a.rightAdjointLaxMonoidal
  intro C D _ _ f
  let adj := changeBaseAdjunction.{w,u,u',w} a
  have hCounit : WeakEquivalence (adj.counit.app D) := by
    apply (weakEquivalence_iff _).2
    rw [catWeakW]
    refine enrichedWeakEquivalences_of_surjective W _ (fun y ↦ ⟨y, rfl⟩) (fun x y ↦ ?_)
    let Z : W := (show D from x) ⟶[W] (show D from y)
    change WeakEquivalence (a.counit.app Z)
    have := hcof (G.obj Z)
    have : IsFibrant Z := isFibrant_enrichedHom baseCofW catCofW catWeakW D x y
    have hw := (he (G.obj Z) Z (𝟙 _)).mp inferInstance
    rwa [Adjunction.homEquiv_counit, F.map_id, Category.id_comp] at hw
  change WeakEquivalence f ↔ WeakEquivalence ((adj.homEquiv C D).symm f)
  rw [Adjunction.homEquiv_counit]
  constructor
  · intro hf
    have : WeakEquivalence ((changeBase F).map f) := by
      apply (weakEquivalence_iff _).2
      rw [catWeakW]
      exact changeBase_enrichedWeakEquivalence h hcof (catWeakV ▸ mem_weakEquivalences f)
    change WeakEquivalence ((changeBase F).map f ≫ adj.counit.app D)
    infer_instance
  · intro hf
    have : WeakEquivalence ((changeBase F).map f) :=
      weakEquivalence_of_postcomp ((changeBase F).map f) (adj.counit.app D)
    apply (weakEquivalence_iff _).2
    rw [catWeakV]
    exact enrichedWeakEquivalence_of_changeBase h hcof he
      (catWeakW ▸ mem_weakEquivalences ((changeBase F).map f))

end Model

end HigherToposTheory.EnrichedModel
