module

public import HigherToposTheory.Chapter6.RealizationConnectivityTopos
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
public import Examples.RealizationPrismDegree
import all Examples.RealizationPrismDegree
public import Examples.RealizationConnectivityLocalization
import all HigherToposTheory.Chapter6.RealizationLocalization
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Unconditional realization connectivity in ∞-topoi on moving degree-bounded arrows

We exercise the unconditional ∞-topos theorem
`RealizationLocalization.isNConnective_augmentation` (**HTT Lemma 6.5.3.10**) on:

1. `spaces_topos` (`IsInfinityTopos.{u,0} spaces.{u}`) applied to the non-constant,
   finite-degree-bounded moving arrow `movingBoundedArrow.{u} n` for every `n : ℕ`.
2. The polymorphic ambient presheaf ∞-topos
   `PresheafAmbient.presheaves.{u,v} (Δ[1] : SSet.{u})` over the non-discrete
   walking arrow category `(Δ[1] : SSet.{u})` at arbitrary universes `u, v`,
   where the augmented simplicial arrow flips components at the augmentation,
   is an equivalence in degrees `k ≤ n`, **fails** equivalence at degree `n + 1`,
   and has `n`-connective augmentation.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.RealizationLocalization
open HigherToposTheory.RealizationConnectivity.PrismSupply
open scoped Simplicial

universe u v w

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

/-- Unconditional **HTT Lemma 6.5.3.10** applied via `spaces_topos` to the
non-constant, finite-degree-bounded moving arrow `movingBoundedArrow n`. -/
theorem topos_movingBoundedArrow_connective (n : ℕ) :
    IsInfinityTopos.{u,0} spaces.{u} ∧
    Realizes (movingBoundedArrow.{u} n) ∧
    (∀ b : ULift.{u} Bool, ((boundedMap.{u} n).app (op ⦋0⦌) b).1 ≠ b) ∧
    (∀ k ≤ n, IsEquivalenceEdge (term (movingBoundedArrow.{u} n) k)) ∧
    ¬ IsEquivalenceEdge (term (movingBoundedArrow.{u} n) (n + 1)) ∧
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation (movingBoundedArrow.{u} n))) :=
  ⟨spaces_topos,
    movingBoundedArrow_realizes n,
    boundedMap_moves n,
    fun _ hk ↦ movingBoundedArrow_equivalence_le n hk,
    movingBoundedArrow_not_equivalence_succ n,
    isNConnective_augmentation spaces_topos n (movingBoundedArrow.{u} n)
      (movingBoundedArrow_realizes n) (fun _ hk ↦ movingBoundedArrow_equivalence_le n hk)⟩

/-- At degree zero, `movingBoundedArrow 0` is an equivalence in degree `0`,
not an equivalence in degree `1`, and its augmentation is an effective epimorphism. -/
theorem topos_movingBoundedArrow_effectiveEpi :
    IsEffectiveEpimorphism (edgeOfMap (augmentation (movingBoundedArrow.{u} 0))) ∧
    ¬ IsEquivalenceEdge (term (movingBoundedArrow.{u} 0) 1) :=
  ⟨isEffectiveEpimorphism_augmentation spaces_topos (movingBoundedArrow.{u} 0)
      (movingBoundedArrow_realizes 0) (movingBoundedArrow_equivalence_le 0 le_rfl),
    movingBoundedArrow_not_equivalence_succ 0⟩

section WalkingArrowPresheaves

abbrev ArrowSite := (Δ[1] : SSet.{u})

abbrev ArrowPresheaves0 := printedPresheaves ArrowSite.{u}

/-- Constant presheaf embedding `spaces.{u} ⟶ printedPresheaves Δ[1]`. -/
def constArrowPresheaf : spaces.{u} ⟶ ArrowPresheaves0.{u} :=
  curry (snd ((SSet.uliftFunctor.{u+1,u}).obj ArrowSite.{u}.op) spaces.{u})

private def siteZeroVertex : ((SSet.uliftFunctor.{u+1,u}).obj ArrowSite.{u}.op) _⦋0⦌ :=
  ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))

private theorem constArrowPresheaf_eval :
    constArrowPresheaf.{u} ≫ evalAtVertex siteZeroVertex.{u} spaces.{u} = 𝟙 spaces.{u} := by
  rw [constArrowPresheaf, comp_evalAtVertex, uncurry_curry,
    CartesianMonoidalCategory.lift_snd]

private def liftEndpointIndex :
    EndpointSimplexCategory.index.{max (u+1) v} ⟶
      IndAmbient.lift.{u+1,v}.obj EndpointSimplexCategory.index.{u+1} where
  app _ := ↾fun c ↦ ULift.up (c ⋙ (AsSmall.down ⋙ AsSmall.up).op)
  naturality _ _ _ := rfl

/-- Split endpoint extension in `Fun(Δ¹, PresheafAmbient.presheaves.{u,v} Δ[1])`. -/
def presheafSplitBoundedArrow (n : ℕ) :
    EndpointSimplexCategory.index.{max (u+1) v} ⟶
      (ihom (Δ[1] : SSet.{max (u+1) v})).obj (PresheafAmbient.presheaves.{u,v} ArrowSite.{u}) :=
  liftEndpointIndex.{u,v} ≫
    IndAmbient.lift.{u+1,v}.map
      (splitDiscreteArrow (boundedMap.{u} n) ≫ (ihom (Δ[1] : SSet.{u+1})).map constArrowPresheaf) ≫
    IndAmbient.liftArrows.{u+1,v} ArrowPresheaves0.{u}

/-- Non-constant, degree-`n`-bounded augmented simplicial arrow in the ambient
presheaf ∞-topos `PresheafAmbient.presheaves.{u,v} Δ[1]` at arbitrary universes `u, v`. -/
def presheafBoundedArrow (n : ℕ) :
    AugmentedSimplicialObjectIn
      ((ihom (Δ[1] : SSet.{max (u+1) v})).obj (PresheafAmbient.presheaves.{u,v} ArrowSite.{u})) :=
  EndpointSimplexCategory.augmentationInclusion ≫ presheafSplitBoundedArrow.{u,v} n

theorem presheafBoundedArrow_realizes (n : ℕ) :
    Realizes (presheafBoundedArrow.{u,v} n) := by
  intro i
  exact AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension
    (presheafBoundedArrow.{u,v} n ≫ arrowEndpoint _ i)
    (presheafSplitBoundedArrow.{u,v} n ≫ arrowEndpoint _ i)
    (by rw [presheafBoundedArrow, Category.assoc])

private theorem nerveOp_degree_obj0 (k : ℕ) :
    (((nerveOpIso (AsSmall.{w} SimplexCategory)).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌)))).obj 0).unop =
      AsSmall.up.obj ⦋k⦌ := by
  let y := SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))
  let z := (nerveOpIso (AsSmall.{w} SimplexCategory)).inv.app (op ⦋0⦌) y
  have h₁ := (nerveOpIso_hom_app_obj (AsSmall.{w} SimplexCategory) z 0).symm
  have h₂ : (nerveOpIso (AsSmall.{w} SimplexCategory)).hom.app (op ⦋0⦌) z = y :=
    ConcreteCategory.congr_hom ((nerveOpIso _).inv_hom_id_app (op ⦋0⦌)) y
  rw [h₂, Equiv.apply_symm_apply] at h₁
  exact h₁

private theorem liftEndpointIndex_degree (k : ℕ) :
    (simplicialObjectAugmentationInclusion.{max (u+1) v} ≫
      EndpointSimplexCategory.augmentationInclusion ≫ liftEndpointIndex.{u,v}).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))) =
      ULift.up ((simplicialObjectAugmentationInclusion.{u+1} ≫
        EndpointSimplexCategory.augmentationInclusion).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌)))) := by
  rw [simplicialObjectAugmentationInclusion_eq, simplicialObjectAugmentationInclusion_eq]
  apply ULift.ext
  apply ComposableArrows.ext₀
  have hL := congrArg (fun x : AsSmall.{max (u+1) v} SimplexCategory ↦
    op (AsSmall.up.{0, 0, u+1}.obj
      (EndpointSimplexCategory.ordinaryInclusion.obj (AsSmall.down.obj x))))
    (nerveOp_degree_obj0.{max (u+1) v} k)
  have hR := congrArg (fun x : AsSmall.{u+1} SimplexCategory ↦
    op (AsSmall.up.{0, 0, u+1}.obj
      (EndpointSimplexCategory.ordinaryInclusion.obj (AsSmall.down.obj x))))
    (nerveOp_degree_obj0.{u+1} k)
  exact hL.trans hR.symm

private theorem presheafBoundedArrow_term (n k : ℕ) :
    term (presheafBoundedArrow.{u,v} n) k =
      uliftStdMapEquiv.{u+1,v} ⦋1⦌ ArrowPresheaves0.{u}
        (term (movingBoundedArrow.{u} n) k ≫ constArrowPresheaf.{u}) := by
  let g := splitDiscreteArrow (boundedMap.{u} n) ≫
    (ihom (Δ[1] : SSet.{u+1})).map constArrowPresheaf.{u}
  let a₁ : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj ArrowPresheaves0.{u}) :=
    movingBoundedArrow.{u} n ≫ (ihom (Δ[1] : SSet.{u+1})).map constArrowPresheaf.{u}
  rw [← RealizationLocalization.term_map (movingBoundedArrow.{u} n) constArrowPresheaf.{u} k]
  unfold term
  rw [SimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree,
    ← RealizationLocalization.lift_component]
  have hL : (presheafBoundedArrow.{u,v} n).forget.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))) =
      (IndAmbient.liftArrows.{u+1,v} ArrowPresheaves0.{u}).app (op ⦋0⦌)
        ((IndAmbient.lift.{u+1,v}.map g).app (op ⦋0⦌)
          ((simplicialObjectAugmentationInclusion.{max (u+1) v} ≫
            EndpointSimplexCategory.augmentationInclusion ≫ liftEndpointIndex.{u,v}).app (op ⦋0⦌)
              (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))))) := by
    rw [AugmentedSimplicialObjectIn.forget_eq, presheafBoundedArrow, presheafSplitBoundedArrow]
    rfl
  have hR : a₁.forget.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))) =
      g.app (op ⦋0⦌)
        ((simplicialObjectAugmentationInclusion.{u+1} ≫
          EndpointSimplexCategory.augmentationInclusion).app (op ⦋0⦌)
            (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌)))) := by
    rw [AugmentedSimplicialObjectIn.forget_eq]
    dsimp only [a₁, movingBoundedArrow, g]
    rfl
  rw [hL, hR, liftEndpointIndex_degree]
  rfl

private theorem isEquivalenceEdge_ulift {C : SSet.{u+1}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u+1}) ⟶ C) (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (uliftStdMapEquiv.{u+1,v} ⦋1⦌ C f) := by
  let : ((IndAmbient.lift.{u+1,v}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hf
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  have he : SSet.yonedaEquiv (uliftStdMapEquiv.{u+1,v} ⦋1⦌ C f) =
      ULift.up.{v} (SSet.yonedaEquiv f) := rfl
  let upEdge {x y : C _⦋0⦌} (d : SSet.Edge x y) :
      SSet.Edge (X := (IndAmbient.lift.{u+1,v}).obj C) (ULift.up x) (ULift.up y) :=
    ⟨ULift.up d.edge, congrArg ULift.up d.src_eq, congrArg ULift.up d.tgt_eq⟩
  let upComp {x y z : C _⦋0⦌} {e₁ : SSet.Edge x y} {e₂ : SSet.Edge y z} {e₃ : SSet.Edge x z}
      (c : SSet.Edge.CompStruct e₁ e₂ e₃) :
      SSet.Edge.CompStruct (upEdge e₁) (upEdge e₂) (upEdge e₃) :=
    { simplex := ULift.up c.simplex
      d₂ := congrArg ULift.up c.d₂
      d₀ := congrArg ULift.up c.d₀
      d₁ := congrArg ULift.up c.d₁ }
  refine ⟨⟨upEdge I.inv, ?_, ?_⟩⟩
  · exact (upComp I.homInvId).ofEq he.symm rfl rfl
  · exact (upComp I.invHomId).ofEq rfl he.symm rfl

theorem presheafBoundedArrow_equivalence_le (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    IsEquivalenceEdge (term (presheafBoundedArrow.{u,v} n) k) := by
  let : ArrowPresheaves0.{u}.Quasicategory := presheaves.quasicategory ArrowSite.{u}
  rw [presheafBoundedArrow_term]
  exact isEquivalenceEdge_ulift _
    (RealizationLocalization.map_equivalence constArrowPresheaf.{u} _
      (movingBoundedArrow_equivalence_le n hk))

theorem presheafBoundedArrow_not_equivalence_succ (n : ℕ) :
    ¬ IsEquivalenceEdge (term (presheafBoundedArrow.{u,v} n) (n + 1)) := by
  let : ArrowPresheaves0.{u}.Quasicategory := presheaves.quasicategory ArrowSite.{u}
  rw [presheafBoundedArrow_term]
  intro h
  have h₁ : IsEquivalenceEdge
      (term (movingBoundedArrow.{u} n) (n + 1) ≫ constArrowPresheaf.{u}) :=
    isEquivalenceEdge_of_ulift.{u+1,v} _ h
  have h₂ := RealizationLocalization.map_equivalence
    (evalAtVertex siteZeroVertex.{u} spaces.{u}) _ h₁
  rw [Category.assoc, constArrowPresheaf_eval, Category.comp_id] at h₂
  exact movingBoundedArrow_not_equivalence_succ n h₂

/-- Polymorphic-universe witness for unconditional **HTT Lemma 6.5.3.10** on
`PresheafAmbient.presheaves.{u,v} Δ[1]`: realizes both endpoints, has
equivalences through degree `n`, fails equivalence at degree `n + 1`, and has
`n`-connective augmentation. -/
theorem presheaves_walkingArrow_movingBounded_connective (n : ℕ) :
    IsInfinityTopos.{u,v} (PresheafAmbient.presheaves.{u,v} (Δ[1] : SSet.{u})) ∧
    Realizes (presheafBoundedArrow.{u,v} n) ∧
    (∀ k ≤ n, IsEquivalenceEdge (term (presheafBoundedArrow.{u,v} n) k)) ∧
    ¬ IsEquivalenceEdge (term (presheafBoundedArrow.{u,v} n) (n + 1)) ∧
    IsNConnective (↑(n : WithTop ℕ))
      (edgeOfMap (augmentation (presheafBoundedArrow.{u,v} n))) :=
  ⟨InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u,v} ArrowSite.{u},
    presheafBoundedArrow_realizes n,
    fun _ hk ↦ presheafBoundedArrow_equivalence_le n hk,
    presheafBoundedArrow_not_equivalence_succ n,
    isNConnective_augmentation_presheaves.{u,v} ArrowSite.{u} n (presheafBoundedArrow.{u,v} n)
      (presheafBoundedArrow_realizes n) (fun _ hk ↦ presheafBoundedArrow_equivalence_le n hk)⟩

end WalkingArrowPresheaves

end HigherToposTheory.SpacesSliceMapping.VertexExample
