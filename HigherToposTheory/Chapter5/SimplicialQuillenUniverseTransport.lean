module

public import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
public import HigherToposTheory.Chapter2.EnrichedCartesianSquares

/-!
# Universe transport of a simplicial Quillen pair

The enriched counit and its mate lift on the original Homs. The ordinary
adjunction and Quillen condition transport along the enrichment equivalences.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open LeanFormalizations.Quasicategories MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

set_option maxHeartbeats 700000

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

set_option backward.isDefEq.respectTransparency false in
private theorem pointNaturality {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    (P Q : EnrichedFunctor V C D) (ε : ∀ a, 𝟙_ V ⟶ P.obj a ⟶[V] Q.obj a)
    (a b : C) :
    (((𝟙_ (Center V)).2.β (a ⟶[V] b)).hom ≫
      (P.map a b ⊗ₘ ε b) ≫ eComp V (P.obj a) (P.obj b) (Q.obj b) =
      (ε a ⊗ₘ Q.map a b) ≫ eComp V (P.obj a) (Q.obj a) (Q.obj b)) ↔
    (P.map a b ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (P.obj a))
        (ForgetEnrichment.homOf V (ε b)) =
      Q.map a b ≫ eHomWhiskerRight V (ForgetEnrichment.homOf V (ε a))
        (ForgetEnrichment.of V (Q.obj b))) := by
  rw [Center.tensorUnit_β]
  refine (cancel_epi (λ_ (a ⟶[V] b)).inv).symm.trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [eHomWhiskerLeft, eHomWhiskerRight]
  change _ ↔ P.map a b ≫ (ρ_ _).inv ≫ _ ◁ ε b ≫ _ =
    Q.map a b ≫ (λ_ _).inv ≫ ε a ▷ _ ≫ _
  simp only [tensorHom_def (P.map a b) (ε b), tensorHom_def' (ε a) (Q.map a b),
    Category.assoc, rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc]
  exact Iff.rfl

variable {C D : Type (max u v)} [EnrichedCategory V C] [EnrichedCategory V D]
  (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C)

set_option backward.isDefEq.respectTransparency false in
theorem counitMate_lift (c : C) (d : D) (ε : 𝟙_ V ⟶ F.obj (G.obj d) ⟶[V] d) :
    simplicialCounitMate (liftFunctor C F) (liftFunctor D G) c (d := d)
        (Functor.LaxMonoidal.ε L ≫ (L).map ε) =
      (L).map (counitMate F G c d ε) := by
  unfold simplicialCounitMate counitMate
  rw [Functor.map_comp]
  congr 1
  rw [enrichedHomPostcompose_formula]
  have h := whiskerLeft_map D (ForgetEnrichment.of V (F.obj c))
    (ForgetEnrichment.homOf V ε)
  rw [eHomWhiskerLeft] at h
  change (ρ_ _).inv ≫ _ ◁
    ForgetEnrichment.homTo W ((ordinaryEquiv D).functor.map (ForgetEnrichment.homOf V ε)) ≫ _ = _ at h
  rw [ordinaryEquiv_homTo, ForgetEnrichment.homTo_homOf] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The lifted enriched adjunction has the lifted original counit. -/
def EnrichedAdjunction.lift (A : EnrichedAdjunction F G) :
    SimplicialEnrichedAdjunction (liftFunctor C F) (liftFunctor D G) where
  counit :=
    { app := fun d ↦ Functor.LaxMonoidal.ε L ≫ (L).map (A.counit.app d)
      naturality := by
        intro a b
        let P := (enrichedFunctorTransport L G).comp W (enrichedFunctorTransport L F)
        let Q := EnrichedFunctor.id W (TransportEnrichment L D)
        let e (d : TransportEnrichment L D) :
            𝟙_ W ⟶ (P.obj d ⟶[W] Q.obj d) :=
          Functor.LaxMonoidal.ε L ≫ (L).map (A.counit.app d)
        have h := (pointNaturality (G.comp V F) (EnrichedFunctor.id V D)
          A.counit.app a b).1 (A.counit.naturality a b)
        refine (pointNaturality P Q e a b).2 ?_
        let εa := ForgetEnrichment.homOf V (A.counit.app a)
        let εb := ForgetEnrichment.homOf V (A.counit.app b)
        change _ ≫ eHomWhiskerLeft W ((ordinaryEquiv D).functor.obj
          (ForgetEnrichment.of V (F.obj (G.obj a))))
          ((ordinaryEquiv D).functor.map εb) =
          _ ≫ eHomWhiskerRight W ((ordinaryEquiv D).functor.map εa)
          ((ordinaryEquiv D).functor.obj (ForgetEnrichment.of V b))
        rw [whiskerLeft_map, whiskerRight_map]
        change ((L).map (G.map a b) ≫ (L).map (F.map (G.obj a) (G.obj b))) ≫
          (L).map (eHomWhiskerLeft V _ εb) =
          𝟙 _ ≫ (L).map (eHomWhiskerRight V εa _)
        rw [← Functor.map_comp, ← Functor.map_comp, ← (L).map_id, ← Functor.map_comp]
        exact congrArg ((L).map) h }
  isIso_mate c d := by
    change IsIso (simplicialCounitMate (liftFunctor C F) (liftFunctor D G) c (d := d)
      (Functor.LaxMonoidal.ε L ≫ (L).map (A.counit.app d)))
    rw [counitMate_lift]
    let := A.isIso_mate c d
    infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem forget_map_lift {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    (liftFunctor C F).forget.map ((ordinaryEquiv C).functor.map f) =
      (ordinaryEquiv D).functor.map (F.forget.map f) := by
  have h := ordinaryEquiv_homTo C f
  change ForgetEnrichment.homTo W ((ordinaryEquiv C).functor.map f) =
    Functor.LaxMonoidal.ε L ≫ (L).map (ForgetEnrichment.homTo V f) at h
  have w := congrArg (fun k ↦ k ≫ (L).map
    (F.map (ForgetEnrichment.to V a) (ForgetEnrichment.to V b))) h
  rw [Category.assoc, ← Functor.map_comp] at w
  exact congrArg (ForgetEnrichment.homOf W) w

set_option backward.isDefEq.respectTransparency false in
theorem ordinaryEquiv_functor_map_map {a b : ForgetEnrichment W (lifted C)} (f : a ⟶ b) :
    (ordinaryEquiv C).functor.map ((ordinaryEquiv C).inverse.map f) = f := by
  change ForgetEnrichment.homOf W
    ((liftPointEquiv _) ((liftPointEquiv _).symm (ForgetEnrichment.homTo W f))) = f
  rw [Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem forget_inverse_map_lift {a b : ForgetEnrichment W (lifted C)} (f : a ⟶ b) :
    (ordinaryEquiv D).inverse.map ((liftFunctor C F).forget.map f) =
      F.forget.map ((ordinaryEquiv C).inverse.map f) := by
  have h := forget_map_lift F ((ordinaryEquiv C).inverse.map f)
  rw [ordinaryEquiv_functor_map_map] at h
  rw [h, ordinaryEquiv_inverse_map_map]

set_option backward.isDefEq.respectTransparency false in
def forgetConjugateIso :
    ((ordinaryEquiv C).inverse ⋙ F.forget) ⋙ (ordinaryEquiv D).functor ≅
      (liftFunctor C F).forget :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, Functor.comp_map]
    rw [← forget_inverse_map_lift F f, ordinaryEquiv_functor_map_map])

set_option backward.isDefEq.respectTransparency false in
/-- Conjugate the original ordinary adjunction along the ordinary enrichment
equivalences. The comparison isomorphisms are identities on objects. -/
def liftOrdinaryAdjunction (adj : F.forget ⊣ G.forget) :
    (liftFunctor C F).forget ⊣ (liftFunctor D G).forget :=
  ((((ordinaryEquiv C).symm.toAdjunction.comp adj).comp
      (ordinaryEquiv D).toAdjunction).ofNatIsoLeft (forgetConjugateIso F)).ofNatIsoRight
    ((Functor.associator _ _ _).symm ≪≫ forgetConjugateIso G)

attribute [local instance] liftedModel

variable [ModelCategory (ForgetEnrichment V C)] [ModelCategory (ForgetEnrichment V D)]

set_option backward.isDefEq.respectTransparency false in
theorem liftQuillen {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) :
    IsQuillenAdjunction (liftOrdinaryAdjunction F G adj) where
  map_cofibration {_ _} f hf := by
    change cofibrations _ ((ordinaryEquiv D).inverse.map ((liftFunctor C F).forget.map f))
    rw [forget_inverse_map_lift]
    exact q.map_cofibration _ hf
  map_trivialCofibration {_ _} f hf := by
    change cofibrations _ ((ordinaryEquiv D).inverse.map ((liftFunctor C F).forget.map f)) ∧
      weakEquivalences _ ((ordinaryEquiv D).inverse.map ((liftFunctor C F).forget.map f))
    rw [forget_inverse_map_lift]
    exact q.map_trivialCofibration _ hf

omit [ModelCategory (ForgetEnrichment V D)] in
theorem isCofibrant_lift_iff (a : C) :
    IsCofibrant (ForgetEnrichment.of (C := lifted C) W a) ↔ IsCofibrant (ForgetEnrichment.of V a) :=
  (isCofibrant_iff_of_isInitial ((ordinaryEquiv C).functor.map (initial.to _))
    (initialIsInitial.isInitialObj (ordinaryEquiv C).functor _)).trans
      ((cofibration_map_iff C _).trans (isCofibrant_iff_of_isInitial _ initialIsInitial).symm)

omit [ModelCategory (ForgetEnrichment V D)] in
theorem isFibrant_lift_iff (a : C) :
    IsFibrant (ForgetEnrichment.of (C := lifted C) W a) ↔ IsFibrant (ForgetEnrichment.of V a) :=
  (isFibrant_iff_of_isTerminal ((ordinaryEquiv C).functor.map (terminal.from _))
    (terminalIsTerminal.isTerminalObj (ordinaryEquiv C).functor _)).trans
      ((fibration_map_iff C _).trans (isFibrant_iff_of_isTerminal _ terminalIsTerminal).symm)

end HigherToposTheory.SplitUniverseQuillen
