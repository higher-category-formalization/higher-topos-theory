module

public import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter5.PresheafSlices
public import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.TopologicalNerveCounit
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter5.RightExactUniverse
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.TwoVariableOpposite
import all HigherToposTheory.Chapter5.SpacesDiagramClassification
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Left exactness of colimit-preserving functors out of presheaves

Formalization of [HTT Proposition 6.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=580)
(April 9, 2017, printed p. 562, PDF p. 580) for ∞-topoi (`IsInfinityTopos`):
if `D` is a small quasicategory admitting finite limits (`AdmitsFiniteColimits D.op`) and `Y`
is an ∞-topos, then a small-colimit-preserving functor `F : P(D) ⟶ Y` is left exact whenever
`yoneda D ≫ F` is left exact.

The printed statement (targets satisfying the Giraud axioms) is
`HigherToposTheory.PresheafAmbient.isLeftExact_of_yoneda_giraud`, which is the canonical
ledger entry for 6.1.5.2. The ∞-topos form here is kept because the implication from
Definition 6.1.0.4 to the Giraud axioms (part of Theorem 6.1.0.6) is not yet formalized.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Filteredness of the classified category of elements of a left exact functor -/

private theorem finite_op_of_finite {K : SSet.{u}} (hK : K.Finite) : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

/-- Lifting an extension along a monomorphism across a homotopy of diagrams in a quasicategory,
retaining that the lifted extension is homotopic to the original one. -/
private theorem exists_extend_homotopic_of_areHomotopic {A B Q : SSet.{u}} [Q.Quasicategory]
    (i : A ⟶ B) [Mono i] {d d' : A ⟶ Q} (h : AreHomotopic d d')
    (g' : B ⟶ Q) (hg' : i ≫ g' = d') :
    ∃ g : B ⟶ Q, i ≫ g = d ∧ AreHomotopic g' g := by
  let : (functorSimplicialSet B Q).Quasicategory := functorSimplicialSet_quasicategory B Q
  let : (functorSimplicialSet A Q).Quasicategory := functorSimplicialSet_quasicategory A Q
  let r : (ihom B).obj Q ⟶ (ihom A).obj Q := (pre i).app Q
  have hFib : SSet.categoricalFibrations r :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_pre_of_mono i Q)
  obtain ⟨e⟩ := h.symm
  let v₀ : ((ihom B).obj Q) _⦋0⦌ := SSet.functionSpaceVertexEquiv B Q g'
  have hr₀ : r.app (op ⦋0⦌) v₀ = SSet.functionSpaceVertexEquiv A Q d' := by
    change ((pre i).app Q).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv B Q g') = _
    rw [functionSpaceVertexEquiv_pre, hg']
  obtain ⟨k, hk₀, hk₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  have hLiftEdge := (SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges r).1 hFib
  let edgeMap : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj Q :=
    SSet.yonedaEquiv.symm (SSet.coherentIso.hom.map k).edge
  have hStart : SSet.yonedaEquiv.symm v₀ ≫ r = SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeMap := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hr₀,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have hSrc : ((ihom A).obj Q).δ (1 : Fin 2) (SSet.coherentIso.hom.map k).edge =
        k.app (op ⦋0⦌) SSet.coherentIso.x₀ := (SSet.coherentIso.hom.map k).src_eq
    rw [hSrc, hk₀]
    exact (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv A Q d').symm
  have hInv : Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv edgeMap)).InvStruct := by
    rw [Equiv.apply_symm_apply]
    exact ⟨(SSet.coherentIso.invStructHom.map k).ofEq (SSet.Edge.mk'_edge _).symm⟩
  obtain ⟨l, hlL, hlR, hlInv⟩ := hLiftEdge.2 (SSet.yonedaEquiv.symm v₀) edgeMap hStart hInv
  let v₁ : ((ihom B).obj Q) _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ l)
  refine ⟨(SSet.functionSpaceVertexEquiv B Q).symm v₁, ?_, ?_⟩
  · apply (SSet.functionSpaceVertexEquiv A Q).injective
    have hPre : ((pre i).app Q).app (op ⦋0⦌) v₁ =
        SSet.functionSpaceVertexEquiv A Q (i ≫ (SSet.functionSpaceVertexEquiv B Q).symm v₁) := by
      rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv B Q) v₁, functionSpaceVertexEquiv_pre,
        Equiv.symm_apply_apply]
    rw [← hPre]
    have hv₁ : ((pre i).app Q).app (op ⦋0⦌) v₁ =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeMap) := by
      change SSet.yonedaEquiv ((SSet.stdSimplex.δ (0 : Fin 2) ≫ l) ≫ r) = _
      rw [Category.assoc, hlR]
    rw [hv₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    have hTgt : ((ihom A).obj Q).δ (0 : Fin 2) (SSet.coherentIso.hom.map k).edge =
        k.app (op ⦋0⦌) SSet.coherentIso.x₁ := (SSet.coherentIso.hom.map k).tgt_eq
    rw [hTgt, hk₁]
    exact functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv A Q d
  · let eB := SSet.Edge.mk' (SSet.yonedaEquiv l)
    have hIso : IsIso (SSet.HomotopyCategory.homMk eB) :=
      (isIso_homMk_iff_nonempty_invStruct eB).2 hlInv
    have hSrcB : ((ihom B).obj Q).δ (1 : Fin 2) (SSet.yonedaEquiv l) = v₀ := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hlL, Equiv.apply_symm_apply]
    have hTgtB : ((ihom B).obj Q).δ (0 : Fin 2) (SSet.yonedaEquiv l) = v₁ := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
    change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv B Q).symm g') ≅
      HomotopyCategory.mk ((functorSimplicialSetVertexEquiv B Q).symm _))
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hSrcB.symm) ≪≫
      asIso (SSet.HomotopyCategory.homMk eB) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgtB)⟩

/-- Lifting an extension along a monomorphism across a homotopy of diagrams in a quasicategory. -/
private theorem exists_extend_of_areHomotopic {A B Q : SSet.{u}} [Q.Quasicategory]
    (i : A ⟶ B) [Mono i] {d d' : A ⟶ Q} (h : AreHomotopic d d')
    (g' : B ⟶ Q) (hg' : i ≫ g' = d') :
    ∃ g : B ⟶ Q, i ≫ g = d :=
  let ⟨g, hg, _⟩ := exists_extend_homotopic_of_areHomotopic i h g' hg'
  ⟨g, hg⟩

/-- Natural isomorphism `((ulift X).op) ≅ ulift (X.op)`. -/
private def uliftOpIso (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).op ≅ (SSet.uliftFunctor.{v, u}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x).down)
      invFun := fun x ↦ SSet.opObjEquiv.symm (ULift.up (SSet.opObjEquiv x.down))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private theorem uliftOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (uliftOpIso.{u, v} X).hom ≫ (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) ≫
        (uliftOpIso.{u, v} Y).inv =
      SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Lift a limit cone along `SSet.uliftFunctor` by opposing, applying `IndAmbient.liftCone`,
and taking opposites back. -/
private theorem exists_limitDiagram_ulift {K D : SSet.{u}} [D.Quasicategory]
    (c₀ : simplicialLeftCone K ⟶ D) (hc₀ : IsLimitDiagram c₀) :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj D,
      simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫ c =
        (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeDiagram.app K ≫ c₀) ∧
      IsLimitDiagram c := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 inferInstance
  let : (U.obj D).op.Quasicategory := HigherToposTheory.quasicategory_op
  let c₀Op : simplicialRightCone K.op ⟶ D.op := oppositeLimitConeDiagram c₀
  have hc₀Op : IsColimitDiagram c₀Op :=
    (isLimitDiagram_iff_isColimitDiagram_opposite c₀).1 hc₀
  let cLiftOp : simplicialRightCone (U.obj K.op) ⟶ U.obj D.op :=
    IndAmbient.liftCone.{u, u + 1} c₀Op
  have hcLiftOp : IsColimitDiagram cLiftOp :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀Op).2 hc₀Op
  let eK := uliftOpIso.{u, u + 1} K
  let eD := (uliftOpIso.{u, u + 1} D).symm
  let cOp : simplicialRightCone (U.obj K).op ⟶ (U.obj D).op :=
    (simplicialRightConeFunctor.map eK.hom ≫ cLiftOp) ≫ eD.hom
  have hcOp : IsColimitDiagram cOp := by
    have h1 : IsColimitDiagram (simplicialRightConeFunctor.map eK.hom ≫ cLiftOp) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) cLiftOp).1 hcLiftOp
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eD.hom) _).2 h1
  let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let c : simplicialLeftCone (U.obj K) ⟶ U.obj D :=
    SSet.opFunctor.preimage ((simplicialLeftConeOpIso (U.obj K)).hom ≫ cOp)
  have hc_opp : oppositeLimitConeDiagram c = cOp := by
    change (simplicialLeftConeOpIso (U.obj K)).inv ≫
      SSet.opFunctor.map (SSet.opFunctor.preimage ((simplicialLeftConeOpIso (U.obj K)).hom ≫ cOp)) = cOp
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  refine ⟨c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).2 (hc_opp.symm ▸ hcOp)⟩
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change SSet.opFunctor.map (simplicialLeftConeDiagram.app (U.obj K) ≫ c) =
    SSet.opFunctor.map (U.map (simplicialLeftConeDiagram.app K ≫ c₀))
  rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
  change simplicialRightConeDiagram.app (U.obj K).op ≫ oppositeLimitConeDiagram c = _
  rw [hc_opp]
  dsimp only [cOp]
  rw [← Category.assoc, ← Category.assoc, ← simplicialRightConeDiagram.naturality eK.hom]
  change (eK.hom ≫ simplicialRightConeDiagram.app (U.obj K.op)) ≫ cLiftOp ≫ eD.hom = _
  rw [Category.assoc eK.hom, ← Category.assoc _ cLiftOp, IndAmbient.liftCone_diagram]
  have hBaseOp : simplicialRightConeDiagram.app K.op ≫ c₀Op =
      SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ c₀) := by
    dsimp only [c₀Op, oppositeLimitConeDiagram]
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← SSet.opFunctor.map_comp]
  rw [hBaseOp]
  exact uliftOpIso_naturality.{u, u + 1} (simplicialLeftConeDiagram.app K ≫ c₀)

private theorem functionSpaceVertexEquiv_symm_eq_lift {A B : SSet.{u}}
    (v : ((ihom A).obj B) _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv A B).symm v =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ uncurry (SSet.yonedaEquiv.symm v) := by
  apply (SSet.functionSpaceVertexEquiv A B).injective
  rw [Equiv.apply_symm_apply, functionSpaceVertexEquiv_eq_yoneda_curry_fst]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_curry, ← Category.assoc]
  have h1 : fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) =
      𝟙 (A ⊗ (Δ[0] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h1, Category.id_comp]

private theorem simplicialLeftConeOpIso_inv_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    (simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map (simplicialLeftConeFunctor.map f) =
      simplicialRightConeFunctor.map (SSet.opFunctor.map f) ≫ (simplicialLeftConeOpIso L).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  change (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) L).hom) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 L.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) =
    ((simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hNat := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) f
  rw [SSet.opFunctor.map_id] at hNat
  rw [hNat, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- If `D` is a small quasicategory admitting finite limits and `f : U(D) ⟶ spaces.{u}` is
left exact, then the opposite of the pointed-spaces pullback along `f` is filtered. -/
theorem isFiltered_op_pointedPullback_of_isLeftExact {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ spaces.{u}) (hf : IsLeftExact f) :
    IsFiltered (pullback pointedSpacesProjection f).op := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let E := pullback pointedSpacesProjection f
  let q : E ⟶ U.obj D := pullback.snd pointedSpacesProjection f
  have hq : leftFibrations q :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : InnerFibration q :=
    (innerFibration_iff q).2 (leftFibrations_le_innerFibrations q hq)
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration q
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  rw [isFiltered_iff]
  refine ⟨inferInstance, fun K hK d ↦ ?_⟩
  let dOp : K.op ⟶ E :=
    SSet.opFunctor.map d ≫ (SSet.opFunctorCompOpFunctorIso.app E).hom
  have hKopFin : K.op.Finite := finite_op_of_finite hK
  -- Shrink `K.op` to `SSet.{u}` to obtain a limit cone in `D`, then lift back to `U.obj D`
  let : K.op.Finite := hKopFin
  let : FunctorToTypes.Small.{u} K.op := by
    intro m
    let : Fintype (K.op.obj m) := Fintype.ofFinite (K.op.obj m)
    infer_instance
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K.op
  let eK : U.obj K₀ ≅ K.op := IndAmbient.shrinkLiftIso.{u, u + 1} K.op
  have hK₀Fin : K₀.Finite := by
    have hUK₀ : (U.obj K₀).Finite := by
      rw [← isKappaSmall_aleph0_iff.{u + 1, u}] at hKopFin ⊢
      exact hKopFin.of_mono eK.hom
    rw [← isKappaSmall_aleph0_iff.{u + 1, u}] at hUK₀
    rw [← isKappaSmall_aleph0_iff.{u, u}]
    exact (isKappaSmall_ulift_iff.{u, u + 1, u} K₀ Cardinal.aleph0.{u}).1 hUK₀
  let b₀ : K₀ ⟶ D := (fullyFaithfulSSetULift.{u, u + 1}).preimage (eK.hom ≫ dOp ≫ q)
  have hb₀ : U.map b₀ = eK.hom ≫ dOp ≫ q := (fullyFaithfulSSetULift.{u, u + 1}).map_preimage _
  let : K₀.Finite := hK₀Fin
  obtain ⟨c₀_v, hc₀_lim_v⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hD K₀ b₀
  let c₀ : simplicialLeftCone K₀ ⟶ D := (simplicialOvercategoryVertexEquiv b₀ c₀_v).val
  have hc₀_base : simplicialLeftConeDiagram.app K₀ ≫ c₀ = b₀ :=
    (simplicialOvercategoryVertexEquiv b₀ c₀_v).property
  have hc₀_lim : IsLimitDiagram c₀ :=
    (isInfinityLimit_iff_isLimitDiagram b₀ c₀_v).1 hc₀_lim_v
  obtain ⟨cLift, hcLift_base, hcLift_lim⟩ := exists_limitDiagram_ulift c₀ hc₀_lim
  let c : simplicialLeftCone K.op ⟶ U.obj D :=
    simplicialLeftConeFunctor.map eK.inv ≫ cLift
  have hc_base : simplicialLeftConeDiagram.app K.op ≫ c = dOp ≫ q := by
    dsimp only [c]
    have hNat := simplicialLeftConeDiagram.naturality eK.inv
    change eK.inv ≫ simplicialLeftConeDiagram.app (U.obj K₀) =
      simplicialLeftConeDiagram.app K.op ≫ simplicialLeftConeFunctor.map eK.inv at hNat
    rw [← Category.assoc, ← hNat, Category.assoc, hcLift_base, hc₀_base, hb₀,
      Iso.inv_hom_id_assoc]
  have hc_lim : IsLimitDiagram c := by
    let : (U.obj D).op.Quasicategory := HigherToposTheory.quasicategory_op
    have h1 : IsColimitDiagram (oppositeLimitConeDiagram cLift) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite cLift).1 hcLift_lim
    apply (isLimitDiagram_iff_isColimitDiagram_opposite c).2
    have h2 : oppositeLimitConeDiagram c =
        simplicialRightConeFunctor.map (SSet.opFunctor.map eK.inv) ≫
          oppositeLimitConeDiagram cLift := by
      dsimp only [oppositeLimitConeDiagram, c]
      rw [SSet.opFunctor.map_comp, ← Category.assoc, simplicialLeftConeOpIso_inv_naturality,
        Category.assoc]
    rw [h2]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (SSet.opFunctor.map eK.inv)) _).1 h1
  have hUD : AdmitsFiniteColimits (U.obj D).op := by
    apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
    intro J hJ g
    let : FunctorToTypes.Small.{u} J := fun m ↦ by
      let : Fintype (J.obj m) := Fintype.ofFinite (J.obj m)
      infer_instance
    let J₀ : SSet.{u} := FunctorToTypes.shrink.{u} J
    let eJ : U.obj J₀ ≅ J := IndAmbient.shrinkLiftIso.{u, u + 1} J
    have hJ₀Fin : J₀.Finite := by
      have hUJ₀ : (U.obj J₀).Finite := by
        rw [← isKappaSmall_aleph0_iff.{u + 1, u}]
        exact ((isKappaSmall_aleph0_iff.{u + 1, u} J).2 hJ).of_mono eJ.hom
      rw [← isKappaSmall_aleph0_iff.{u + 1, u}] at hUJ₀
      rw [← isKappaSmall_aleph0_iff.{u, u}]
      exact (isKappaSmall_ulift_iff.{u, u + 1, u} J₀ Cardinal.aleph0.{u}).1 hUJ₀
    let : J₀.Finite := hJ₀Fin
    let g₀ : J₀ ⟶ D := (fullyFaithfulSSetULift.{u, u + 1}).preimage (eJ.hom ≫ g)
    have hg₀ : U.map g₀ = eJ.hom ≫ g := (fullyFaithfulSSetULift.{u, u + 1}).map_preimage _
    obtain ⟨v₀, hv₀⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hD J₀ g₀
    let r₀ := (simplicialOvercategoryVertexEquiv g₀ v₀).val
    have hr₀_base : simplicialLeftConeDiagram.app J₀ ≫ r₀ = g₀ :=
      (simplicialOvercategoryVertexEquiv g₀ v₀).property
    have hr₀_lim : IsLimitDiagram r₀ := (isInfinityLimit_iff_isLimitDiagram g₀ v₀).1 hv₀
    obtain ⟨rLift, hrLift_base, hrLift_lim⟩ := exists_limitDiagram_ulift r₀ hr₀_lim
    let r : simplicialLeftCone J ⟶ U.obj D := simplicialLeftConeFunctor.map eJ.inv ≫ rLift
    have hr_base : simplicialLeftConeDiagram.app J ≫ r = g := by
      dsimp only [r]
      have hNat := simplicialLeftConeDiagram.naturality eJ.inv
      change eJ.inv ≫ simplicialLeftConeDiagram.app (U.obj J₀) =
        simplicialLeftConeDiagram.app J ≫ simplicialLeftConeFunctor.map eJ.inv at hNat
      rw [← Category.assoc, ← hNat, Category.assoc]
      have hLift' : simplicialLeftConeDiagram.app (SSet.uliftFunctor.obj J₀) ≫ rLift =
          SSet.uliftFunctor.map (simplicialLeftConeDiagram.app J₀ ≫ r₀) := hrLift_base
      rw [hLift', hr₀_base]
      change eJ.inv ≫ U.map g₀ = g
      rw [hg₀, Iso.inv_hom_id_assoc]
    have hr_lim : IsLimitDiagram r := by
      let : (U.obj D).op.Quasicategory := HigherToposTheory.quasicategory_op
      apply (isLimitDiagram_iff_isColimitDiagram_opposite r).2
      have hEq : oppositeLimitConeDiagram r =
          simplicialRightConeFunctor.map (SSet.opFunctor.map eJ.inv) ≫
            oppositeLimitConeDiagram rLift := by
        dsimp only [oppositeLimitConeDiagram, r]
        rw [SSet.opFunctor.map_comp, ← Category.assoc, simplicialLeftConeOpIso_inv_naturality,
          Category.assoc]
      rw [hEq]
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (SSet.opFunctor.map eJ.inv)) _).1
        ((isLimitDiagram_iff_isColimitDiagram_opposite rLift).1 hrLift_lim)
    refine ⟨(simplicialOvercategoryVertexEquiv g).symm ⟨r, hr_base⟩,
      (isInfinityLimit_iff_isLimitDiagram g _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hr_lim
  have hcf_lim : IsLimitDiagram (c ≫ f) :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hUD f).1 hf K.op c hc_lim
  have hRes := (isLimitDiagram_iff_pointedSectionRestriction (c ≫ f)).1 hcf_lim
  -- Build the section over `K.op` from `dOp : K.op ⟶ E` directly in `sectionSpace pointedSpacesProjection`
  let baseMap : K.op ⟶ spaces.{u} := simplicialLeftConeDiagram.app K.op ≫ c ≫ f
  have hdOp_proj : (dOp ≫ pullback.fst pointedSpacesProjection f) ≫ pointedSpacesProjection =
      baseMap := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (dOp ≫ q) ≫ f = simplicialLeftConeDiagram.app K.op ≫ c ≫ f
    rw [← hc_base, Category.assoc]
  let ptBase : (Δ[0] : SSet.{u + 1}) ⟶ sectionSpace pointedSpacesProjection baseMap :=
    (sectionSpaceHomEquiv pointedSpacesProjection baseMap Δ[0]).symm
      ⟨fst K.op Δ[0] ≫ dOp ≫ pullback.fst pointedSpacesProjection f,
        by rw [Category.assoc, hdOp_proj]⟩
  let vBase : (sectionSpace pointedSpacesProjection baseMap) _⦋0⦌ := SSet.yonedaEquiv ptBase
  let res := sectionSpaceRestriction (simplicialLeftConeDiagram.app K.op) pointedSpacesProjection (c ≫ f)
  let : (sectionSpace pointedSpacesProjection (c ≫ f)).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  let : (sectionSpace pointedSpacesProjection (simplicialLeftConeDiagram.app K.op ≫ c ≫ f)).KanComplex :=
    kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection _
  have hEquivRes : SSet.categoricalEquivalences res :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan res).2 hRes
  have hES := ((SimplicialMap.isGeometricEquivalence_iff res).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences res).2 hEquivRes)).2
  obtain ⟨vCone, ⟨isoBase⟩⟩ := hES.mem_essImage (HomotopyCategory.mk vBase)
  induction vCone using HomotopyCategory.rec with
  | mk vCone =>
    let ptCone : (Δ[0] : SSet.{u + 1}) ⟶ sectionSpace pointedSpacesProjection (c ≫ f) :=
      SSet.yonedaEquiv.symm vCone
    let secConeMap : simplicialLeftCone K.op ⟶ simplicialUndercategory onePointSpaceVertex.{u} :=
      lift (𝟙 (simplicialLeftCone K.op)) (stdSimplex.isTerminalObj₀.from _) ≫
        (sectionSpaceHomEquiv pointedSpacesProjection (c ≫ f) Δ[0] ptCone).1
    have hSecCone : secConeMap ≫ pointedSpacesProjection = c ≫ f := by
      dsimp only [secConeMap]
      rw [Category.assoc, (sectionSpaceHomEquiv pointedSpacesProjection (c ≫ f) Δ[0] ptCone).2,
        ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    let s : simplicialLeftCone K.op ⟶ E :=
      pullback.lift secConeMap c hSecCone
    -- Push sections over `baseMap` into `Fun(K.op, E)` by pairing with `simplicialLeftConeDiagram.app K.op ≫ c`
    let SBase := sectionSpace pointedSpacesProjection baseMap
    let projFun : SBase ⟶ (ihom K.op).obj E :=
      curry (pullback.lift
        (sectionSpaceHomEquiv pointedSpacesProjection baseMap SBase (𝟙 SBase)).1
        (fst K.op SBase ≫ simplicialLeftConeDiagram.app K.op ≫ c)
        (by
          rw [(sectionSpaceHomEquiv pointedSpacesProjection baseMap SBase (𝟙 SBase)).2]
          simp only [baseMap, Category.assoc]))
    have hProjUncurry {T : SSet.{u + 1}} (u : T ⟶ SBase) :
        uncurry (u ≫ projFun) =
          pullback.lift (sectionSpaceHomEquiv pointedSpacesProjection baseMap T u).1
            (fst K.op T ≫ simplicialLeftConeDiagram.app K.op ≫ c)
            (by
              rw [(sectionSpaceHomEquiv pointedSpacesProjection baseMap T u).2]
              simp only [baseMap, Category.assoc]) := by
      dsimp only [projFun]
      rw [uncurry_natural_left, uncurry_curry]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        have hPar := sectionSpaceHomEquiv_comp_parameter pointedSpacesProjection baseMap (𝟙 SBase) u
        simpa only [Category.comp_id] using hPar.symm
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
        simp
    have hIsoFun := (mapHomotopyCategory projFun).mapIso isoBase
    have hSrcEq : projFun.app (op ⦋0⦌) (res.app (op ⦋0⦌) vCone) =
        SSet.functionSpaceVertexEquiv K.op E (simplicialLeftConeDiagram.app K.op ≫ s) := by
      have hpt : SSet.yonedaEquiv.symm (projFun.app (op ⦋0⦌) (res.app (op ⦋0⦌) vCone)) =
          (ptCone ≫ res) ≫ projFun := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      apply (SSet.functionSpaceVertexEquiv K.op E).symm.injective
      rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_eq_lift, hpt, hProjUncurry]
      apply pullback.hom_ext
      · rw [Category.assoc _ (pullback.lift _ _ _), pullback.lift_fst,
          Category.assoc (simplicialLeftConeDiagram.app K.op) s, pullback.lift_fst]
        have hRestr : (sectionSpaceHomEquiv pointedSpacesProjection baseMap Δ[0] (ptCone ≫ res)).1 =
            (simplicialLeftConeDiagram.app K.op ▷ Δ[0]) ≫
              (sectionSpaceHomEquiv pointedSpacesProjection (c ≫ f) Δ[0] ptCone).1 :=
          sectionSpaceHomEquiv_comp_restriction pointedSpacesProjection (c ≫ f)
            (simplicialLeftConeDiagram.app K.op) ptCone
        rw [hRestr]
        dsimp only [secConeMap]
        rw [← Category.assoc (lift (𝟙 K.op) _), ← Category.assoc (simplicialLeftConeDiagram.app K.op)]
        congr 1
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.id_comp, Category.assoc, pullback.lift_snd]
    have hTgtEq : projFun.app (op ⦋0⦌) vBase = SSet.functionSpaceVertexEquiv K.op E dOp := by
      have hpt : SSet.yonedaEquiv.symm (projFun.app (op ⦋0⦌) vBase) = ptBase ≫ projFun := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      apply (SSet.functionSpaceVertexEquiv K.op E).symm.injective
      rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_eq_lift, hpt, hProjUncurry]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        have h1 : (sectionSpaceHomEquiv pointedSpacesProjection baseMap Δ[0] ptBase).1 =
            fst K.op Δ[0] ≫ dOp ≫ pullback.fst pointedSpacesProjection f := by
          dsimp only [ptBase]
          rw [Equiv.apply_symm_apply]
        rw [h1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.id_comp, hc_base]
    have hHomOp : AreHomotopic (simplicialLeftConeDiagram.app K.op ≫ s) dOp := by
      change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K.op E).symm _) ≅
        HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K.op E).symm _))
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨eqToIso (congrArg HomotopyCategory.mk hSrcEq.symm) ≪≫ hIsoFun ≪≫
        eqToIso (congrArg HomotopyCategory.mk hTgtEq)⟩
    let sOp : simplicialRightCone K ⟶ E.op :=
      simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        oppositeLimitConeDiagram s
    have hHom : AreHomotopic d (simplicialRightConeDiagram.app K ≫ sOp) := by
      have h1 : AreHomotopic (SSet.opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ s))
          (SSet.opFunctor.map dOp) := hHomOp.op
      have h2 := h1.comp_left (SSet.opFunctorCompOpFunctorIso.app K).inv
      have h3 : (SSet.opFunctorCompOpFunctorIso.app K).inv ≫ SSet.opFunctor.map dOp = d := by
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x; rfl
      have h4 : (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
          SSet.opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ s) =
          simplicialRightConeDiagram.app K ≫ sOp := by
        dsimp only [sOp, oppositeLimitConeDiagram]
        rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram]
        simp only [← Category.assoc]
        congr 2
        exact simplicialRightConeDiagram.naturality (SSet.opFunctorCompOpFunctorIso.app K).inv
      rw [h4, h3] at h2
      exact h2.symm
    let : Mono (simplicialRightConeDiagram.app K) :=
      LeanFormalizations.Quasicategories.mono_inl K (Δ[0] : SSet.{u + 1})
    exact exists_extend_of_areHomotopic (simplicialRightConeDiagram.app K) hHom sOp rfl

/-- The opposite of `printedYonedaDensityIndex A X` is isomorphic to the total space of
`printedOppositeYonedaRepresentedFamily A f` when `X = functionSpaceVertexEquiv _ _ f`. -/
private def printedYonedaDensityIndexOpIso (A : SSet.{u})
    (f : (SSet.uliftFunctor.{u + 1, u}).obj A.op ⟶ spaces.{u}) :
    (printedYonedaDensityIndex A (SSet.functionSpaceVertexEquiv _ _ f)).op ≅
      (printedOppositeYonedaRepresentedFamily A f).left := by
  let X := SSet.functionSpaceVertexEquiv _ _ f
  let pX : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves A := SSet.const X
  let qX : (Δ[0] : SSet.{u + 1}) ⟶ (printedPresheaves A).op := SSet.const (SSet.opObjEquiv.symm X)
  let e0 : (Δ[0] : SSet.{u + 1}).op ≅ Δ[0] := SSet.stdSimplex.opIso ⦋0⦌
  have hConst : e0.inv ≫ SSet.opFunctor.map pX = qX := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  let eUnder : simplicialUndercategory (SSet.opFunctor.map pX) ≅ simplicialUndercategory qX :=
    { hom := simplicialUndercategoryChange (r := qX) (SSet.opFunctor.map pX) e0.inv (𝟙 _)
        (by rw [Category.comp_id]; exact hConst)
      inv := simplicialUndercategoryChange (r := SSet.opFunctor.map pX) qX e0.hom (𝟙 _)
        (by rw [Category.comp_id, ← hConst, Iso.hom_inv_id_assoc])
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (r := qX) (SSet.opFunctor.map pX) e0.inv (𝟙 _) _),
          simplicialUndercategoryHomEquiv_change]
        simp only [Category.comp_id, ← Category.assoc]
        let U₁ := simplicialUndercategory (SSet.opFunctor.map pX)
        have h1 : simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 U₁) ≫
            simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 U₁) = 𝟙 _ := by
          rw [← Functor.map_comp]
          have h2 : (e0.hom ×ₘ 𝟙 U₁) ≫ (e0.inv ×ₘ 𝟙 U₁) = 𝟙 ((Δ[0] : SSet.{u + 1}).op, U₁) := by
            ext <;> simp
          rw [h2, CategoryTheory.Functor.map_id]
        rw [h1, Category.id_comp]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv _ _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_change,
          ← Category.id_comp (simplicialUndercategoryChange (r := SSet.opFunctor.map pX) qX e0.hom (𝟙 _) _),
          simplicialUndercategoryHomEquiv_change]
        simp only [Category.comp_id, ← Category.assoc]
        let U₂ := simplicialUndercategory qX
        have h1 : simplicialJoinBifunctor.map (e0.inv ×ₘ 𝟙 U₂) ≫
            simplicialJoinBifunctor.map (e0.hom ×ₘ 𝟙 U₂) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp]
          have h2 : (e0.inv ×ₘ 𝟙 U₂) ≫ (e0.hom ×ₘ 𝟙 U₂) = 𝟙 ((Δ[0] : SSet.{u + 1}), U₂) := by
            ext; simp
          rw [h2, CategoryTheory.Functor.map_id]
        rw [h1, Category.id_comp] }
  let eLeft : (simplicialOvercategory pX).op ≅ simplicialUndercategory qX :=
    simplicialOvercategoryOpIso pX ≪≫ eUnder
  have hLeft : eLeft.hom ≫ simplicialUndercategoryProjection qX =
      SSet.opFunctor.map (simplicialOvercategoryProjection pX) := by
    dsimp only [eLeft, eUnder, Iso.trans_hom]
    rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
      simplicialOvercategoryOpIso_projection]
  let eRight : ((SSet.uliftFunctor.{u + 1, u}).obj A).op ≅ (SSet.uliftFunctor.{u + 1, u}).obj A.op :=
    uliftOpIso A
  have hRight : eRight.hom ≫ printedOppositeYonedaEmbedding A =
      SSet.opFunctor.map (printedYonedaEmbedding A) := by
    dsimp only [printedOppositeYonedaEmbedding, eRight]
    rw [← Category.assoc]
    have h1 : (uliftOpIso A).hom ≫ (liftedOpposite A).hom = 𝟙 _ := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, Category.id_comp]
  exact opPullbackIso eLeft (Iso.refl _) eRight
    (by simp only [Iso.refl_hom, Category.comp_id]; exact hLeft.symm)
    (by simp only [Iso.refl_hom, Category.comp_id]; exact hRight.symm)

/-- If `D` is a small quasicategory admitting finite limits and `f : U(D) ⟶ spaces.{u}` is
left exact, then the printed Yoneda density index of `f` (viewed as a presheaf on `D.op`)
is filtered. -/
theorem isFiltered_printedYonedaDensityIndex_of_isLeftExact {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ spaces.{u}) (hf : IsLeftExact f) :
    IsFiltered (printedYonedaDensityIndex D.op (SSet.functionSpaceVertexEquiv _ _
      ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctorCompOpFunctorIso.app D).hom ≫ f))) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let eD : U.obj D.op.op ≅ U.obj D := U.mapIso (SSet.opFunctorCompOpFunctorIso.app D)
  let f' : U.obj D.op.op ⟶ spaces.{u} := eD.hom ≫ f
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (U.obj D.op.op).Quasicategory := (quasicategory_ulift_iff D.op.op).2 inferInstance
  have hFiltOrig : IsFiltered (pullback pointedSpacesProjection f).op :=
    isFiltered_op_pointedPullback_of_isLeftExact hD f hf
  let ePb : pullback pointedSpacesProjection f' ≅ pullback pointedSpacesProjection f :=
    { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eD.hom)
        (by rw [pullback.condition, Category.assoc])
      inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ eD.inv)
        (by rw [pullback.condition, Category.assoc, Iso.inv_hom_id_assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hFiltF' : IsFiltered (pullback pointedSpacesProjection f').op :=
    (isKappaFiltered_iff_of_iso (SSet.opFunctor.mapIso ePb) Cardinal.aleph0.{u + 1}).2 hFiltOrig
  have hZig := printedOppositeYonedaRepresentedFamily_zigzag_of_original D.op f'
  have hFiltRep : IsFiltered (printedOppositeYonedaRepresentedFamily D.op f').left.op :=
    (hZig.isKappaFiltered_op_iff Cardinal.aleph0.{u + 1}).2 hFiltF'
  let eIdx : printedYonedaDensityIndex D.op (SSet.functionSpaceVertexEquiv _ _ f') ≅
      (printedOppositeYonedaRepresentedFamily D.op f').left.op :=
    (SSet.opFunctorCompOpFunctorIso.app _).symm ≪≫
      SSet.opFunctor.mapIso (printedYonedaDensityIndexOpIso D.op f')
  exact (isKappaFiltered_iff_of_iso eIdx Cardinal.aleph0.{u + 1}).2 hFiltRep

/-! ### Section 2: `spaceColimitFunctor I` preserves all `u`-small colimits -/

private def preIso {A B : SSet.{u}} (e : A ≅ B) (C : SSet.{u}) :
    (ihom A).obj C ≅ (ihom B).obj C where
  hom := (pre e.inv).app C
  inv := (pre e.hom).app C
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_pre_app, ← Category.id_comp ((pre e.inv).app C), uncurry_pre_app,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_pre_app, ← Category.id_comp ((pre e.hom).app C), uncurry_pre_app,
      ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]

private def coneOpIso (K : SSet.{u + 1}) :
    (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op).op ≅ simplicialRightCone K :=
  simplicialLeftConeOpIso K.op ≪≫
    simplicialRightConeFunctor.mapIso (SSet.opFunctorCompOpFunctorIso.app K)

/-- The opposite of `Fun(Δ[0] ⋆ K.op, spaces.{u}.op)` is isomorphic to
`Fun(K ⋆ Δ[0], spaces.{u})`, intertwining limit cones with colimit cones. -/
private def coneFunOpIso (K : SSet.{u + 1}) :
    ((ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op)).obj spaces.{u}.op).op ≅
      (ihom (simplicialRightCone K)).obj spaces.{u} :=
  functionSpaceOpIso (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op) spaces.{u}.op ≪≫
    preIso (coneOpIso K) spaces.{u}.op.op ≪≫
    (ihom (simplicialRightCone K)).mapIso (SSet.opFunctorCompOpFunctorIso.app spaces.{u})

private theorem coneFunOpIso_hom_vertex (K : SSet.{u + 1})
    (c : simplicialJoin (Δ[0] : SSet.{u + 1}) K.op ⟶ spaces.{u}.op) :
    (coneFunOpIso K).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv _ _ c)) =
      SSet.functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}
        (((coneOpIso K).inv ≫ SSet.opFunctor.map c) ≫
          (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom) := by
  change (((ihom (simplicialRightCone K)).map
      (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom).app (op ⦋0⦌))
    (((pre (coneOpIso K).inv).app spaces.{u}.op.op).app (op ⦋0⦌)
      ((functionSpaceOpIso (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op) spaces.{u}.op).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv _ _ c)))) = _
  rw [functionSpaceOpIso_vertex, functionSpaceVertexEquiv_pre]
  exact functionSpaceVertexEquiv_post ((coneOpIso K).inv ≫ SSet.opFunctor.map c)
    (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom

private theorem coneFunOpIso_vertex_isColimit_iff (K : SSet.{u + 1})
    (v : ((ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op)).obj spaces.{u}.op) _⦋0⦌) :
    IsColimitDiagram ((SSet.functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        ((coneFunOpIso K).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v))) ↔
      IsLimitDiagram ((SSet.functionSpaceVertexEquiv (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op)
        spaces.{u}.op).symm v) := by
  let c : simplicialJoin (Δ[0] : SSet.{u + 1}) K.op ⟶ spaces.{u}.op :=
    (SSet.functionSpaceVertexEquiv _ _).symm v
  have hv : v = SSet.functionSpaceVertexEquiv _ _ c := (Equiv.apply_symm_apply _ _).symm
  have hc' : (SSet.functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
      ((coneFunOpIso K).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) =
      ((coneOpIso K).inv ≫ SSet.opFunctor.map c) ≫
        (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom := by
    rw [hv, coneFunOpIso_hom_vertex, Equiv.symm_apply_apply]
  rw [hc']
  let : spaces.{u}.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : spaces.{u}.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  have h1 : IsColimitDiagram (((coneOpIso K).inv ≫ SSet.opFunctor.map c) ≫
        (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom) ↔
      IsColimitDiagram ((coneOpIso K).inv ≫ SSet.opFunctor.map c) :=
    isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (C := spaces.{u}.op.op) (D := spaces.{u})
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom) _
  rw [h1]
  have h2 : (coneOpIso K).inv ≫ SSet.opFunctor.map c =
      simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        oppositeLimitConeDiagram c := by
    dsimp only [coneOpIso, oppositeLimitConeDiagram, Iso.trans_inv, Functor.mapIso_inv]
    rw [Category.assoc]
  rw [h2]
  have h3 : IsColimitDiagram
      (simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        oppositeLimitConeDiagram c) ↔
      IsColimitDiagram (oppositeLimitConeDiagram c) :=
    (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (SSet.opFunctorCompOpFunctorIso.app K).inv) _).symm
  rw [h3, isLimitDiagram_iff_isColimitDiagram_opposite]

set_option maxHeartbeats 600000 in
/-- `spaceColimitFunctor I` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_spaceColimitFunctor (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    PresheafAmbient.PreservesSmallColimits.{u} (spaceColimitFunctor I) := by
  intro K hK c hc
  let : spaces.{u}.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : spaces.{u}.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  -- Every diagram `K.op ⟶ spaces.{u}.op` has a limit cone (dual of `exists_colimitDiagram_spaces`).
  have hLimOp : ∀ g : K.op ⟶ spaces.{u}.op,
      ∃ d : simplicialJoin (Δ[0] : SSet.{u + 1}) K.op ⟶ spaces.{u}.op,
        simplicialJoinInr Δ[0] K.op ≫ d = g ∧ IsLimitDiagram d := by
    intro g
    let g' : K ⟶ spaces.{u} :=
      (SSet.opFunctorCompOpFunctorIso.app K).inv ≫ SSet.opFunctor.map g ≫
        (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom
    obtain ⟨q, hq_base, hq_colim⟩ := exists_colimitDiagram_spaces g'
    let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let qOp : simplicialRightCone K.op.op ⟶ spaces.{u}.op.op :=
      simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).hom ≫
        q ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).inv
    let d' : simplicialLeftCone K.op ⟶ spaces.{u}.op :=
      SSet.opFunctor.preimage ((simplicialLeftConeOpIso K.op).hom ≫ qOp)
    have hd'_opp : oppositeLimitConeDiagram d' = qOp := by
      change (simplicialLeftConeOpIso K.op).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.preimage ((simplicialLeftConeOpIso K.op).hom ≫ qOp)) = qOp
      rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
    have hqOp_colim : IsColimitDiagram qOp := by
      have h1 : IsColimitDiagram (simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ q) :=
        (isColimitDiagram_restrict_iff (isCofinal_of_isIso (SSet.opFunctorCompOpFunctorIso.app K).hom) q).1 hq_colim
      dsimp only [qOp]
      rw [← Category.assoc]
      exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).2 h1
    refine ⟨d', ?_, (isLimitDiagram_iff_isColimitDiagram_opposite d').2 (hd'_opp.symm ▸ hqOp_colim)⟩
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ d') = SSet.opFunctor.map g
    rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
    change simplicialRightConeDiagram.app K.op.op ≫ oppositeLimitConeDiagram d' = _
    rw [hd'_opp]
    dsimp only [qOp]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc,
      ← Category.assoc _ q]
    change (SSet.opFunctorCompOpFunctorIso.app K).hom ≫
      (simplicialRightConeDiagram.app K ≫ q) ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).inv = _
    rw [hq_base]
    dsimp only [g']
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  -- Apply `exists_fixedShapeLimitCompletion` to `K.op` and `spaces.{u}.op` and dualize!
  let X := (ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op)).obj spaces.{u}.op
  let P := limitConeObjects K.op spaces.{u}.op
  let r := (pre (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op)).app spaces.{u}.op
  obtain ⟨s, q, hq_i, hs_r, _, _, hqEq, hTF, _, hAdj⟩ := exists_fixedShapeLimitCompletion hLimOp
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let : (fullSubcategory X P : SSet.{u + 1}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : ((ihom K.op).obj spaces.{u}.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K.op).obj spaces.{u}.op).op.Quasicategory := HigherToposTheory.quasicategory_op
  -- The inclusion `iOp : (fullSubcategory X P).op ⟶ X.op` is a LEFT adjoint!
  have hAdjOp : IsQuasicategoryLeftAdjoint (SSet.opFunctor.map (fullSubcategory X P).ι)
      (SSet.opFunctor.map (r ≫ q)) := hAdj.op
  -- Transport `Q := spaceColimitCone I ≫ (pre c).app spaces.{u}` into `X.op` along `coneFunOpIso K`.
  let Q : simplicialRightCone I ⟶ (ihom (simplicialRightCone K)).obj spaces.{u} :=
    spaceColimitCone I ≫ (pre c).app spaces.{u}
  have hQColim : IsColimitDiagram Q :=
    isColimitDiagram_spaceFamily_pre c (isColimitDiagram_spaceColimitCone I)
  let QOp : simplicialRightCone I ⟶ X.op := Q ≫ (coneFunOpIso K).inv
  have hQOpColim : IsColimitDiagram QOp :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (coneFunOpIso K).inv) Q).2 hQColim
  -- Every vertex of the base of `QOp` lies in `(fullSubcategory X P).op`.
  let baseOp : I ⟶ X.op := simplicialRightConeDiagram.app I ≫ QOp
  have hBaseMem : ∀ i : I _⦋0⦌,
      P (SSet.HomotopyCategory.mk (SSet.opObjEquiv (baseOp.app (op ⦋0⦌) i))) := by
    intro i
    let v : X _⦋0⦌ := SSet.opObjEquiv (baseOp.app (op ⦋0⦌) i)
    have hvEq : (coneFunOpIso K).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v) =
        (simplicialRightConeDiagram.app I ≫ Q).app (op ⦋0⦌) i := by
      dsimp only [v, baseOp, QOp]
      rw [Equiv.symm_apply_apply]
      change (((simplicialRightConeDiagram.app I ≫ Q) ≫ (coneFunOpIso K).inv) ≫
        (coneFunOpIso K).hom).app (op ⦋0⦌) i = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hQi : (simplicialRightConeDiagram.app I ≫ Q).app (op ⦋0⦌) i =
        SSet.functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}
          (c ≫ evalAtVertex i spaces.{u}) := by
      dsimp only [Q]
      rw [← Category.assoc, spaceColimitCone_base]
      have hBaseI : curry ((β_ ((ihom I).obj spaces.{u}) I).hom ≫ (ihom.ev I).app spaces.{u}) =
          universalEvaluation I spaces.{u} := by
        dsimp only [universalEvaluation, transposeFamily]
        rw [uncurry_id_eq_ev]
      rw [hBaseI]
      change ((pre c).app spaces.{u}).app (op ⦋0⦌) ((universalEvaluation I spaces.{u}).app (op ⦋0⦌) i) = _
      have h2 : (universalEvaluation I spaces.{u}).app (op ⦋0⦌) i =
          SSet.functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u}
            (evalAtVertex i spaces.{u}) := by
        apply (SSet.functionSpaceVertexEquiv _ _).symm.injective
        rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_eq_lift]
        have hy : SSet.yonedaEquiv.symm ((universalEvaluation I spaces.{u}).app (op ⦋0⦌) i) =
            SSet.yonedaEquiv.symm i ≫ universalEvaluation I spaces.{u} := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hy, uncurry_natural_left]
        dsimp only [universalEvaluation, transposeFamily]
        rw [uncurry_curry, uncurry_id_eq_ev, ← Category.id_comp (evalAtVertex i spaces.{u}),
          comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc, ← Category.assoc]
        congr 1
      rw [h2]
      exact functionSpaceVertexEquiv_pre c (evalAtVertex i spaces.{u})
    have hColimCi : IsColimitDiagram (c ≫ evalAtVertex i spaces.{u}) :=
      (isColimitDiagram_functorSpaces_iff c).1 hc i
    change IsLimitDiagram ((SSet.functionSpaceVertexEquiv
      (simplicialJoin (Δ[0] : SSet.{u + 1}) K.op) spaces.{u}.op).symm v)
    rw [← coneFunOpIso_vertex_isColimit_iff K v, hvEq, hQi, Equiv.symm_apply_apply]
    exact hColimCi
  -- Factor `baseOp` through `iOp := opFunctor.map (fullSubcategory X P).ι`
  let baseRange : Subcomplex.range (SSet.opFunctor.map baseOp ≫ (SSet.opFunctorCompOpFunctorIso.app X).hom) ≤
      fullSubcategory X P := by
    apply range_le_fullSubcategory_of_vertices
    intro i
    obtain ⟨j, rfl⟩ := SSet.opObjEquiv.symm.surjective i
    exact hBaseMem j
  let b₀Op : I.op ⟶ (fullSubcategory X P : SSet.{u + 1}) :=
    Subcomplex.lift (SSet.opFunctor.map baseOp ≫ (SSet.opFunctorCompOpFunctorIso.app X).hom) baseRange
  let b₀ : I ⟶ (fullSubcategory X P : SSet.{u + 1}).op :=
    (SSet.opFunctorCompOpFunctorIso.app I).inv ≫ SSet.opFunctor.map b₀Op
  have hb₀ : b₀ ≫ SSet.opFunctor.map (fullSubcategory X P).ι = baseOp := by
    dsimp only [b₀]
    rw [Category.assoc, ← SSet.opFunctor.map_comp, Subcomplex.lift_ι]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  -- Since `(fullSubcategory X P).op` is categorically equivalent to `Fun(K, spaces.{u})`, `b₀` has a colimit cone `C₀`.
  let eDiag : ((ihom K.op).obj spaces.{u}.op).op ≅ (ihom K).obj spaces.{u} :=
    functionSpaceOpIso K.op spaces.{u}.op ≪≫
      preIso (SSet.opFunctorCompOpFunctorIso.app K) spaces.{u}.op.op ≪≫
      (ihom K).mapIso (SSet.opFunctorCompOpFunctorIso.app spaces.{u})
  let qOp : ((ihom K.op).obj spaces.{u}.op).op ⟶ (fullSubcategory X P : SSet.{u + 1}).op :=
    SSet.opFunctor.map q
  have hqOpEq : SSet.categoricalEquivalences qOp :=
    (SSet.categoricalEquivalences_op_iff q).2 hqEq.categoricalEquivalences
  let eToFull : (ihom K).obj spaces.{u} ⟶ (fullSubcategory X P : SSet.{u + 1}).op :=
    eDiag.inv ≫ qOp
  have heToFull : SSet.categoricalEquivalences eToFull :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hqOpEq
  let rOp : (fullSubcategory X P : SSet.{u + 1}).op ⟶ ((ihom K.op).obj spaces.{u}.op).op :=
    SSet.opFunctor.map (limitConeRestriction K.op spaces.{u}.op)
  have hqr : q ≫ limitConeRestriction K.op spaces.{u}.op = 𝟙 _ := by
    change q ≫ (fullSubcategory X P).ι ≫ r = 𝟙 _
    rw [← Category.assoc]
    dsimp only [X, P]
    rw [hq_i, hs_r]
  have hqrOp : qOp ≫ rOp = 𝟙 _ := by
    change SSet.opFunctor.map q ≫ SSet.opFunctor.map (limitConeRestriction K.op spaces.{u}.op) = _
    rw [← SSet.opFunctor.map_comp, hqr, SSet.opFunctor.map_id]
  have hrOpEq : SSet.categoricalEquivalences rOp := by
    apply (SSet.categoricalEquivalences_op_iff _).2
    apply categoricalEquivalence_of_rlp_monomorphisms
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  have hb₀_hom : AreHomotopic (b₀ ≫ rOp ≫ qOp) b₀ := by
    have hPost : SSet.categoricalEquivalences ((ihom I).map rOp) := hrOpEq.ihom_map I
    have hFF := ((SimplicialMap.isGeometricEquivalence_iff ((ihom I).map rOp)).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hPost)).1
    have hSame : (b₀ ≫ rOp ≫ qOp) ≫ rOp = b₀ ≫ rOp := by
      rw [Category.assoc b₀, Category.assoc rOp, hqrOp, Category.comp_id]
    have hObjEq : (mapHomotopyCategory ((ihom I).map rOp)).obj
          (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv I _ (b₀ ≫ rOp ≫ qOp))) =
        (mapHomotopyCategory ((ihom I).map rOp)).obj
          (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv I _ b₀)) := by
      change HomotopyCategory.mk (((ihom I).map rOp).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv I _ (b₀ ≫ rOp ≫ qOp))) =
        HomotopyCategory.mk (((ihom I).map rOp).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv I _ b₀))
      rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, hSame]
    obtain ⟨ff⟩ := hFF.ordinary
    change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm _) ≅
      HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm _))
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨ff.preimageIso (eqToIso hObjEq)⟩
  obtain ⟨C₁, hC₁_base, hC₁_colim⟩ := exists_colimitDiagram_functorSpaces (b₀ ≫ rOp ≫ eDiag.hom)
  let iOp : (fullSubcategory X P : SSet.{u + 1}).op ⟶ X.op :=
    SSet.opFunctor.map (fullSubcategory X P).ι
  have hC₁_full : IsColimitDiagram (C₁ ≫ eToFull) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences heToFull C₁).2 hC₁_colim
  let C₂ : simplicialRightCone I ⟶ X.op := (C₁ ≫ eToFull) ≫ iOp
  have hC₂_colim : IsColimitDiagram C₂ :=
    hAdjOp.isColimitDiagram_comp (C₁ ≫ eToFull) hC₁_full
  have hC₂_base : simplicialRightConeDiagram.app I ≫ C₂ = (b₀ ≫ rOp ≫ qOp) ≫ iOp := by
    dsimp only [C₂, eToFull]
    rw [← Category.assoc, ← Category.assoc, hC₁_base]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hBaseHom : AreHomotopic baseOp (simplicialRightConeDiagram.app I ≫ C₂) := by
    rw [hC₂_base, ← hb₀]
    exact (hb₀_hom.comp_right iOp).symm
  let : Mono (simplicialRightConeDiagram.app I) :=
    LeanFormalizations.Quasicategories.mono_inl I (Δ[0] : SSet.{u + 1})
  obtain ⟨C₃, hC₃_base, hC₂₃⟩ :=
    exists_extend_homotopic_of_areHomotopic (simplicialRightConeDiagram.app I) hBaseHom C₂ rfl
  have hC₃_colim : IsColimitDiagram C₃ :=
    (isColimitDiagram_iff_of_areHomotopic hC₂₃).1 hC₂_colim
  -- Compare apices of `C₂`, `C₃`, and `QOp` in `X.op.HomotopyCategory`
  obtain ⟨iso₃Q⟩ := isomorphic_colimitConeApex_of_same_base hC₃_colim hQOpColim hC₃_base
  have hApex₂₃ : AreHomotopic (simplicialRightConePoint.app I ≫ C₂)
      (simplicialRightConePoint.app I ≫ C₃) := hC₂₃.comp_left (simplicialRightConePoint.app I)
  obtain ⟨iso₂₃_fun⟩ := hApex₂₃
  let ptEv : (ihom (Δ[0] : SSet.{u + 1})).obj X.op ⟶ X.op :=
    evalAtVertex (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) X.op
  have hPtEv (g : (Δ[0] : SSet.{u + 1}) ⟶ X.op) :
      ptEv.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm g) = SSet.yonedaEquiv g := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, evalAtVertex_app_zero,
      Equiv.symm_apply_apply]
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  let iso₂₃ : HomotopyCategory.mk (colimitConeApex C₂) ≅ HomotopyCategory.mk (colimitConeApex C₃) :=
    eqToIso (congrArg HomotopyCategory.mk (hPtEv (simplicialRightConePoint.app I ≫ C₂)).symm) ≪≫
      (mapHomotopyCategory ptEv).mapIso iso₂₃_fun ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hPtEv (simplicialRightConePoint.app I ≫ C₃)))
  let iso₂Q : HomotopyCategory.mk (colimitConeApex C₂) ≅ HomotopyCategory.mk (colimitConeApex QOp) :=
    iso₂₃ ≪≫ iso₃Q
  -- Since `colimitConeApex C₂` lies in `P` and `P` is closed under isomorphisms, `colimitConeApex QOp` lies in `P`!
  have hApexC₂Mem : P (HomotopyCategory.mk (SSet.opObjEquiv (colimitConeApex C₂))) := by
    have hEq : colimitConeApex C₂ =
        iOp.app (op ⦋0⦌) (colimitConeApex (C₁ ≫ eToFull)) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ (C₁ ≫ eToFull) ≫ iOp) = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    have hOpVal : SSet.opObjEquiv (colimitConeApex C₂) =
        (fullSubcategory X P).ι.app (op ⦋0⦌) (SSet.opObjEquiv (colimitConeApex (C₁ ≫ eToFull))) := by
      rw [hEq]; rfl
    rw [hOpVal]
    exact (mem_fullSubcategory_obj_zero P _).1 (SSet.opObjEquiv (colimitConeApex (C₁ ≫ eToFull))).property
  have hApexHomOp : AreHomotopic
      (SSet.const (colimitConeApex C₂) : (Δ[0] : SSet.{u + 1}) ⟶ X.op)
      (SSet.const (colimitConeApex QOp) : (Δ[0] : SSet.{u + 1}) ⟶ X.op) := by
    let constMap : X.op ⟶ (ihom (Δ[0] : SSet.{u + 1})).obj X.op :=
      curry (snd (Δ[0] : SSet.{u + 1}) X.op)
    have hConst (v : X.op _⦋0⦌) :
        constMap.app (op ⦋0⦌) v = SSet.functionSpaceVertexEquiv Δ[0] X.op (SSet.const v) := by
      apply (SSet.functionSpaceVertexEquiv Δ[0] X.op).symm.injective
      rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_eq_lift]
      have hy : SSet.yonedaEquiv.symm (constMap.app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ constMap := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hy, uncurry_natural_left]
      dsimp only [constMap]
      rw [uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    change Nonempty (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm _) ≅
      HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm _))
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨eqToIso (congrArg HomotopyCategory.mk (hConst _).symm) ≪≫
      (mapHomotopyCategory constMap).mapIso iso₂Q ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hConst _))⟩
  have hApexHomX : AreHomotopic
      (SSet.const (SSet.opObjEquiv (colimitConeApex C₂)) : (Δ[0] : SSet.{u + 1}) ⟶ X)
      (SSet.const (SSet.opObjEquiv (colimitConeApex QOp)) : (Δ[0] : SSet.{u + 1}) ⟶ X) := by
    have h1 := (hApexHomOp.op.comp_left (SSet.stdSimplex.opIso ⦋0⦌).inv).comp_right
      (SSet.opFunctorCompOpFunctorIso.app X).hom
    have hEq (v : X.op _⦋0⦌) :
        ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X.op)) ≫
            (SSet.opFunctorCompOpFunctorIso.app X).hom =
          SSet.const (SSet.opObjEquiv v) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rwa [hEq, hEq] at h1
  obtain ⟨isoX_fun⟩ := hApexHomX
  let ptEvX : (ihom (Δ[0] : SSet.{u + 1})).obj X ⟶ X :=
    evalAtVertex (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) X
  have hPtEvX (v : X _⦋0⦌) :
      ptEvX.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv _ _).symm (SSet.const v)) = v := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, evalAtVertex_app_zero,
      Equiv.symm_apply_apply]
    simp [SSet.const]
  let isoX : HomotopyCategory.mk (SSet.opObjEquiv (colimitConeApex C₂)) ≅
      HomotopyCategory.mk (SSet.opObjEquiv (colimitConeApex QOp)) :=
    eqToIso (congrArg HomotopyCategory.mk (hPtEvX _).symm) ≪≫
      (mapHomotopyCategory ptEvX).mapIso isoX_fun ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hPtEvX _))
  have hApexQOpMem : P (HomotopyCategory.mk (SSet.opObjEquiv (colimitConeApex QOp))) :=
    limitConeObjects_isClosed.of_iso isoX hApexC₂Mem
  -- Finally identify `colimitConeApex QOp` under `coneFunOpIso K` with `c ≫ spaceColimitFunctor I`!
  have hApexQ : colimitConeApex Q =
      SSet.functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}
        (c ≫ spaceColimitFunctor I) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ spaceColimitCone I ≫ (pre c).app spaces.{u}) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    have hSpace : SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ spaceColimitCone I) =
        SSet.functionSpaceVertexEquiv _ _ (spaceColimitFunctor I) := by
      dsimp only [spaceColimitFunctor]
      exact (Equiv.apply_symm_apply _ _).symm
    rw [hSpace]
    exact functionSpaceVertexEquiv_pre c (spaceColimitFunctor I)
  have hApexQOp : (coneFunOpIso K).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm
      (SSet.opObjEquiv (colimitConeApex QOp))) = colimitConeApex Q := by
    rw [Equiv.symm_apply_apply]
    change (coneFunOpIso K).hom.app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ Q ≫ (coneFunOpIso K).inv)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have hLimApex : IsColimitDiagram
      ((SSet.functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        ((coneFunOpIso K).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm
          (SSet.opObjEquiv (colimitConeApex QOp))))) :=
    (coneFunOpIso_vertex_isColimit_iff K (SSet.opObjEquiv (colimitConeApex QOp))).2 hApexQOpMem
  rwa [hApexQOp, hApexQ, Equiv.symm_apply_apply] at hLimApex

/-! ### Section 3: Symmetry of the printed Yoneda map and density comparison -/

private theorem reversedNerveIso_involutive (B : SmallSimplicialCategory.{u}) :
    SSet.opFunctor.map (reversedNerveIso B).hom ≫
        (reversedNerveIso (NativeCoherentOpposite.O B)).hom ≫
        simplicialNerveFunctor.map (NativeCoherentOpposite.opOpHom B) =
      (SSet.opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj B)).hom := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  let s₀ : cosimplicialThickening.{u}.obj d.unop ⟶ B :=
    SSet.opObjEquiv (SSet.opObjEquiv s)
  change ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        (enrichedOppositeFunctor s₀)))).comp SSet.{u} (NativeCoherentOpposite.opOpHom B) = s₀
  have hRev : (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      ((NativeCoherentOpposite.opHom (NativeCoherentOpposite.revForward d.unop)).comp SSet.{u}
        (NativeCoherentOpposite.opOpHom (cosimplicialThickening.{u}.obj d.unop))) =
      𝟙 (cosimplicialThickening.{u}.obj d.unop) := by
    have hBack : (NativeCoherentOpposite.opHom (NativeCoherentOpposite.revForward d.unop)).comp SSet.{u}
        (NativeCoherentOpposite.opOpHom (cosimplicialThickening.{u}.obj d.unop)) =
        NativeCoherentOpposite.revBack d.unop := by
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
      apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro q; rfl
    rw [hBack]
    exact (NativeCoherentOpposite.stdOppositeIso d.unop).hom_inv_id
  have hFactor : ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        (enrichedOppositeFunctor s₀)))).comp SSet.{u} (NativeCoherentOpposite.opOpHom B) =
      ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        ((NativeCoherentOpposite.opHom (NativeCoherentOpposite.revForward d.unop)).comp SSet.{u}
          (NativeCoherentOpposite.opOpHom (cosimplicialThickening.{u}.obj d.unop)))).comp
            SSet.{u} s₀ := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro q; rfl
  rw [hFactor, hRev]
  exact Category.id_comp s₀

private theorem printedYonedaOppositeRealization_cancel (A : SSet.{u}) :
    coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
        printedYonedaOppositeRealization A.op ≫
        NativeCoherentOpposite.opHom (printedYonedaOppositeRealization A) ≫
        NativeCoherentOpposite.opOpHom (coherentRealization.obj A) =
      𝟙 (coherentRealization.obj A) := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change coherentRealizationAdjunction.unit.app A ≫
      simplicialNerveFunctor.map _ =
    coherentRealizationAdjunction.unit.app A ≫
      simplicialNerveFunctor.map (𝟙 (coherentRealization.obj A))
  rw [simplicialNerveFunctor.map_id]
  have hRhs : coherentRealizationAdjunction.unit.app A ≫
      𝟙 (simplicialNerveFunctor.obj (coherentRealization.obj A)) =
      coherentRealizationAdjunction.unit.app A := Category.comp_id _
  rw [hRhs]
  have h1 (X : SSet.{u}) : coherentRealizationAdjunction.unit.app X.op ≫
      simplicialNerveFunctor.map (printedYonedaOppositeRealization X) =
      SSet.opFunctor.map (coherentRealizationAdjunction.unit.app X) ≫
        (reversedNerveIso (coherentRealization.obj X)).hom :=
    (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  simp only [simplicialNerveFunctor.map_comp, ← Category.assoc]
  have hNatU := coherentRealizationAdjunction.unit.naturality (SSet.opFunctorCompOpFunctorIso.app A).inv
  change (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ coherentRealizationAdjunction.unit.app A.op.op =
    coherentRealizationAdjunction.unit.app A ≫
      simplicialNerveFunctor.map (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv) at hNatU
  rw [← hNatU, Category.assoc (SSet.opFunctorCompOpFunctorIso.app A).inv, h1 A.op]
  simp only [Category.assoc]
  rw [← Category.assoc (reversedNerveIso _).hom, ← reverseNerve_naturality, Category.assoc,
    ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp, h1 A,
    SSet.opFunctor.map_comp, Category.assoc, reversedNerveIso_involutive]
  have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality (coherentRealizationAdjunction.unit.app A)
  change (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
    (SSet.opFunctor ⋙ SSet.opFunctor).map (coherentRealizationAdjunction.unit.app A) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app _ = _
  rw [hNat]
  exact Iso.inv_hom_id_assoc (SSet.opFunctorCompOpFunctorIso.app A)
    (coherentRealizationAdjunction.unit.app A)

/-- The mate `printedYonedaOppositeRealization A : R(A.op) ⟶ O(R(A))` is an isomorphism. -/
private def printedYonedaOppositeRealizationIso (A : SSet.{u}) :
    coherentRealization.obj A.op ≅ NativeCoherentOpposite.O (coherentRealization.obj A) where
  hom := printedYonedaOppositeRealization A
  inv :=
    NativeCoherentOpposite.opHom
      (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
        printedYonedaOppositeRealization A.op) ≫
    NativeCoherentOpposite.opOpHom (coherentRealization.obj A.op)
  hom_inv_id := by
    apply (coherentRealizationAdjunction.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change coherentRealizationAdjunction.unit.app A.op ≫
        simplicialNerveFunctor.map _ =
      coherentRealizationAdjunction.unit.app A.op ≫
        simplicialNerveFunctor.map (𝟙 (coherentRealization.obj A.op))
    rw [simplicialNerveFunctor.map_id]
    have hRhs : coherentRealizationAdjunction.unit.app A.op ≫
        𝟙 (simplicialNerveFunctor.obj (coherentRealization.obj A.op)) =
        coherentRealizationAdjunction.unit.app A.op := Category.comp_id _
    rw [hRhs, simplicialNerveFunctor.map_comp, ← Category.assoc]
    have h1 : coherentRealizationAdjunction.unit.app A.op ≫
        simplicialNerveFunctor.map (printedYonedaOppositeRealization A) =
        SSet.opFunctor.map (coherentRealizationAdjunction.unit.app A) ≫
          (reversedNerveIso (coherentRealization.obj A)).hom :=
      (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [h1, simplicialNerveFunctor.map_comp, Category.assoc, ← Category.assoc (reversedNerveIso _).hom,
      ← reverseNerve_naturality, ← Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp]
    have h2 : coherentRealizationAdjunction.unit.app A ≫
        simplicialNerveFunctor.map (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
          printedYonedaOppositeRealization A.op) =
        (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
          SSet.opFunctor.map (coherentRealizationAdjunction.unit.app A.op) ≫
          (reversedNerveIso (coherentRealization.obj A.op)).hom := by
      rw [simplicialNerveFunctor.map_comp, ← Category.assoc]
      have hNatU := coherentRealizationAdjunction.unit.naturality (SSet.opFunctorCompOpFunctorIso.app A).inv
      change (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ coherentRealizationAdjunction.unit.app A.op.op =
        coherentRealizationAdjunction.unit.app A ≫
          simplicialNerveFunctor.map (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv) at hNatU
      rw [← hNatU, Category.assoc]
      have h1op : coherentRealizationAdjunction.unit.app A.op.op ≫
          simplicialNerveFunctor.map (printedYonedaOppositeRealization A.op) =
          SSet.opFunctor.map (coherentRealizationAdjunction.unit.app A.op) ≫
            (reversedNerveIso (coherentRealization.obj A.op)).hom :=
        (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
      rw [h1op]
    rw [h2, SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
      Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map _)), reversedNerveIso_involutive]
    have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality (coherentRealizationAdjunction.unit.app A.op)
    change SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map (coherentRealizationAdjunction.unit.app A.op) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app _ = _
    rw [hNat, ← Category.assoc]
    have hInv : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
        SSet.opFunctorCompOpFunctorIso.hom.app ((𝟭 SSet).obj A.op) = 𝟙 A.op := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hInv]
    exact Category.id_comp (coherentRealizationAdjunction.unit.app A.op)
  inv_hom_id := by
    let : NativeCoherentOpposite.enrichedOp.{u}.IsEquivalence :=
      NativeCoherentOpposite.opEquiv.{u}.isEquivalence_functor
    apply NativeCoherentOpposite.opEquiv.{u}.fullyFaithfulFunctor.map_injective
    let O_R := NativeCoherentOpposite.O (coherentRealization.obj A)
    let lhs := (NativeCoherentOpposite.opHom
      (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
        printedYonedaOppositeRealization A.op) ≫
      NativeCoherentOpposite.opOpHom (coherentRealization.obj A.op)) ≫
      printedYonedaOppositeRealization A
    change NativeCoherentOpposite.opHom lhs = NativeCoherentOpposite.enrichedOp.map (𝟙 O_R)
    rw [NativeCoherentOpposite.enrichedOp.map_id]
    have hConj : NativeCoherentOpposite.toOpOpHom (coherentRealization.obj A) ≫
        NativeCoherentOpposite.opHom lhs ≫
        NativeCoherentOpposite.opOpHom (coherentRealization.obj A) =
        𝟙 (coherentRealization.obj A) := by
      dsimp only [lhs]
      change NativeCoherentOpposite.toOpOpHom (coherentRealization.obj A) ≫
        NativeCoherentOpposite.enrichedOp.map
          ((NativeCoherentOpposite.opHom
            (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
              printedYonedaOppositeRealization A.op) ≫
            NativeCoherentOpposite.opOpHom (coherentRealization.obj A.op)) ≫
            printedYonedaOppositeRealization A) ≫
        NativeCoherentOpposite.opOpHom (coherentRealization.obj A) = 𝟙 _
      rw [NativeCoherentOpposite.enrichedOp.map_comp, NativeCoherentOpposite.enrichedOp.map_comp]
      simp only [Category.assoc]
      have hNat1 :
          NativeCoherentOpposite.toOpOpHom (coherentRealization.obj A) ≫
            NativeCoherentOpposite.enrichedOp.map (NativeCoherentOpposite.opHom
              (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
                printedYonedaOppositeRealization A.op)) =
          (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
              printedYonedaOppositeRealization A.op) ≫
            NativeCoherentOpposite.toOpOpHom (NativeCoherentOpposite.O (coherentRealization.obj A.op)) :=
        (NativeCoherentOpposite.involution.inv.naturality
          (coherentRealization.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫
            printedYonedaOppositeRealization A.op)).symm
      rw [← Category.assoc (NativeCoherentOpposite.toOpOpHom _), hNat1, Category.assoc]
      have hCancelOp : NativeCoherentOpposite.toOpOpHom (NativeCoherentOpposite.O (coherentRealization.obj A.op)) ≫
          NativeCoherentOpposite.enrichedOp.map (NativeCoherentOpposite.opOpHom (coherentRealization.obj A.op)) =
          𝟙 (NativeCoherentOpposite.O (coherentRealization.obj A.op)) := by
        refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
          change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp)
      rw [← Category.assoc (NativeCoherentOpposite.toOpOpHom _), hCancelOp, Category.id_comp,
        Category.assoc]
      exact printedYonedaOppositeRealization_cancel A
    let e := NativeCoherentOpposite.involution.app (coherentRealization.obj A)
    have h1 : e.inv ≫ NativeCoherentOpposite.opHom lhs ≫ e.hom = 𝟙 _ := hConj
    calc
      NativeCoherentOpposite.opHom lhs = e.hom ≫ (e.inv ≫ NativeCoherentOpposite.opHom lhs ≫ e.hom) ≫ e.inv := by
        simp [Category.assoc]
      _ = e.hom ≫ 𝟙 _ ≫ e.inv := by rw [h1]
      _ = 𝟙 _ := by simp

/-- `cgRealizationEnrichmentFunctor ⋙ cgSingularEnrichmentFunctor` commutes strictly with
taking enriched opposites `O`. -/
private def rsEnrichmentOpIso (C : SmallSimplicialCategory.{u}) :
    cgSingularEnrichmentFunctor.obj (cgRealizationEnrichmentFunctor.obj (NativeCoherentOpposite.O C)) ≅
      NativeCoherentOpposite.O
        (cgSingularEnrichmentFunctor.obj (cgRealizationEnrichmentFunctor.obj C)) := by
  letI : BraidedCategory CompactlyGeneratedWeakHausdorff.{u} :=
    BraidedCategory.ofCartesianMonoidalCategory
  have hBraidR (A B : SSet.{u}) :
      CategoryTheory.Functor.LaxMonoidal.μ cgGeometricRealization A B ≫
          cgGeometricRealization.map (β_ A B).hom =
        (β_ (cgGeometricRealization.obj A) (cgGeometricRealization.obj B)).hom ≫
          CategoryTheory.Functor.LaxMonoidal.μ cgGeometricRealization B A := by
    rw [← cancel_mono (CategoryTheory.Functor.Monoidal.μIso cgGeometricRealization B A).inv]
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, CategoryTheory.Functor.Monoidal.μ_snd,
        ← cgGeometricRealization.map_comp]
    · simp [Category.assoc, CategoryTheory.Functor.Monoidal.μ_fst,
        ← cgGeometricRealization.map_comp]
  have hBraidS (A B : CompactlyGeneratedWeakHausdorff.{u}) :
      CategoryTheory.Functor.LaxMonoidal.μ cgSingular A B ≫ cgSingular.map (β_ A B).hom =
        (β_ (cgSingular.obj A) (cgSingular.obj B)).hom ≫
          CategoryTheory.Functor.LaxMonoidal.μ cgSingular B A := by
    rw [← cancel_mono (CategoryTheory.Functor.Monoidal.μIso cgSingular B A).inv]
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, CategoryTheory.Functor.Monoidal.μ_snd, ← cgSingular.map_comp]
    · simp [Category.assoc, CategoryTheory.Functor.Monoidal.μ_fst, ← cgSingular.map_comp]
  have hComp (x y z : NativeCoherentOpposite.O C) :
      let R := cgGeometricRealization.{u}
      let S := cgSingular.{u}
      let A := (y.unop ⟶[SSet.{u}] x.unop)
      let B := (z.unop ⟶[SSet.{u}] y.unop)
      CategoryTheory.Functor.LaxMonoidal.μ S (R.obj A) (R.obj B) ≫
          S.map (CategoryTheory.Functor.LaxMonoidal.μ R A B ≫
            R.map ((β_ A B).hom ≫ eComp SSet.{u} z.unop y.unop x.unop)) =
        (β_ (S.obj (R.obj A)) (S.obj (R.obj B))).hom ≫
          CategoryTheory.Functor.LaxMonoidal.μ S (R.obj B) (R.obj A) ≫
            S.map (CategoryTheory.Functor.LaxMonoidal.μ R B A ≫
              R.map (eComp SSet.{u} z.unop y.unop x.unop)) := by
    intro R S A B
    rw [R.map_comp, ← Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ R A B),
      hBraidR A B, Category.assoc, S.map_comp,
      ← Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ S _ _),
      hBraidS (R.obj A) (R.obj B), Category.assoc]
  exact
    { hom :=
        { obj := fun x ↦ x
          map := fun _ _ ↦ 𝟙 _
          map_id := fun _ ↦ Category.comp_id _
          map_comp := fun x y z ↦ by
            rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
            exact hComp x y z }
      inv :=
        { obj := fun x ↦ x
          map := fun _ _ ↦ 𝟙 _
          map_id := fun _ ↦ Category.comp_id _
          map_comp := fun x y z ↦ by
            rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
            exact (hComp x y z).symm }
      hom_inv_id := EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
        change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp)
      inv_hom_id := EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
        change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp) }

/-- The canonical isomorphism `realizationSingularCategory A.op ≅ O (realizationSingularCategory A)`. -/
private def rsOpIso (A : SSet.{u}) :
    realizationSingularCategory A.op ≅ NativeCoherentOpposite.O (realizationSingularCategory A) :=
  (cgRealizationEnrichmentFunctor ⋙ cgSingularEnrichmentFunctor).mapIso
      (printedYonedaOppositeRealizationIso A) ≪≫
    rsEnrichmentOpIso (coherentRealization.obj A)

private theorem rsUnit_rsOpIso (A : SSet.{u}) :
    rsUnit A.op ≫ (rsOpIso A).hom =
      printedYonedaOppositeRealization A ≫ NativeCoherentOpposite.opHom (rsUnit A) := by
  dsimp only [rsOpIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, rsUnit]
  have hNat := cgEnrichmentAdjunction.unit.naturality (printedYonedaOppositeRealization A)
  change cgEnrichmentAdjunction.unit.app (coherentRealization.obj A.op) ≫
    ((cgRealizationEnrichmentFunctor ⋙ cgSingularEnrichmentFunctor).map
      (printedYonedaOppositeRealization A) ≫ (rsEnrichmentOpIso (coherentRealization.obj A)).hom) = _
  rw [← Category.assoc, ← hNat, Category.assoc]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (((printedYonedaOppositeRealization A).map x y ≫
      cgGeometricRealizationAdjunction.unit.app _) ≫ 𝟙 _) ≫ 𝟙 _ =
    (printedYonedaOppositeRealization A).map x y ≫ cgGeometricRealizationAdjunction.unit.app _
  rw [Category.comp_id, Category.comp_id]

private theorem isIso_enrichedFunctor_map_of_iso {C E : SmallSimplicialCategory.{u}}
    (ψ : C ≅ E) (a b : C) : IsIso (ψ.hom.map a b) := by
  have hAux : ∀ {X : SmallSimplicialCategory.{u}} (F : X ⟶ X) (hF : F = 𝟙 X) (x y : X),
      F.map x y ≫ eqToHom (by rw [hF]; rfl) = 𝟙 (x ⟶[SSet.{u}] y) := by
    intro X F hF x y; subst hF
    change 𝟙 (x ⟶[SSet.{u}] y) ≫ 𝟙 _ = 𝟙 _; exact Category.comp_id _
  have ha : ψ.inv.obj (ψ.hom.obj a) = a :=
    congrArg (fun k : C ⟶ C ↦ k.obj a) ψ.hom_inv_id
  have hb : ψ.inv.obj (ψ.hom.obj b) = b :=
    congrArg (fun k : C ⟶ C ↦ k.obj b) ψ.hom_inv_id
  let invMap : (ψ.hom.obj a ⟶[SSet.{u}] ψ.hom.obj b) ⟶ (a ⟶[SSet.{u}] b) :=
    ψ.inv.map (ψ.hom.obj a) (ψ.hom.obj b) ≫ eqToHom (by rw [ha, hb])
  have hL : ψ.hom.map a b ≫ invMap = 𝟙 _ := by
    have h1 := hAux (ψ.hom ≫ ψ.inv) ψ.hom_inv_id a b
    have hEq : (ψ.hom ≫ ψ.inv).map a b ≫ eqToHom (by rw [ψ.hom_inv_id]; rfl) =
        ψ.hom.map a b ≫ invMap := by
      dsimp only [invMap]
      rw [← Category.assoc]
      rfl
    exact hEq.symm.trans h1
  have hMove : ∀ {a' b' : C} (ha' : a' = a) (hb' : b' = b),
      eqToHom (by rw [ha', hb']) ≫ ψ.hom.map a b =
        ψ.hom.map a' b' ≫ eqToHom (by rw [ha', hb']) := by
    intro a' b' ha' hb'; subst ha'; subst hb'
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hR : invMap ≫ ψ.hom.map a b = 𝟙 _ := by
    dsimp only [invMap]
    rw [Category.assoc, hMove ha hb, ← Category.assoc]
    have h1 := hAux (ψ.inv ≫ ψ.hom) ψ.inv_hom_id (ψ.hom.obj a) (ψ.hom.obj b)
    exact h1
  exact ⟨⟨invMap, hL, hR⟩⟩

/-- An isomorphism of locally Kan small simplicial categories induces a homotopy between
their lifted two-variable Hom nerves. -/
private theorem areHomotopic_twoVariableHom_of_iso {C E : SmallSimplicialCategory.{u}}
    (ψ : C ≅ E)
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) :
    AreHomotopic
      (liftedSimplicialNerveMap (coherentTwoVariableHom C hC))
      (liftedSimplicialNerveMap
        ((SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).comp SSet.{u}
          (coherentTwoVariableHom E hE))) := by
  let P := SimplicialCategoryProduct.obj (NativeCoherentOpposite.O C) C
  let B := NativeCoherentOpposite.O P
  let : EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}
  let kanForget : EnrichedFunctor SSet.{u} KanCat.{u} SSet.{u} :=
    { obj := fun X ↦ X.obj
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun _ _ _ ↦ by
        rw [RelativeNerve.kanComposition, MonoidalCategory.id_tensorHom_id, Category.id_comp,
          Category.comp_id] }
  let F₁ : SimplicialPresheaf B :=
    (NativeCoherentOpposite.opOpHom P).comp SSet.{u}
      ((coherentTwoVariableHom C hC).comp SSet.{u} kanForget)
  let F₂ : SimplicialPresheaf B :=
    (NativeCoherentOpposite.opOpHom P).comp SSet.{u}
      (((SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).comp SSet.{u}
        (coherentTwoVariableHom E hE)).comp SSet.{u} kanForget)
  have hF₁ : ∀ x : B, (F₁.value x).KanComplex := fun x ↦ hC x.unop.1.unop x.unop.2
  have hF₂ : ∀ x : B, (F₂.value x).KanComplex := fun x ↦
    hE (ψ.hom.obj x.unop.1.unop) (ψ.hom.obj x.unop.2)
  let α : F₁.Transformation F₂ :=
    SimplicialPresheaf.Transformation.ofAction
      (fun x ↦ ψ.hom.map x.unop.1.unop x.unop.2)
      (fun x y ↦ by
        have hAct₁ : F₁.action x y =
            (β_ _ _).hom ≫ homAction (B := C) y.unop x.unop := by
          dsimp only [SimplicialPresheaf.action, F₁]
          congr 1
          change uncurry (𝟙 _ ≫ (coherentTwoVariableHom C hC).map y.unop x.unop ≫ 𝟙 _) = _
          rw [Category.id_comp, Category.comp_id]
          exact uncurry_curry _
        have hAct₂ : F₂.action x y =
            (β_ _ _).hom ≫ ((homValue E _ ◁
              (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).map y.unop x.unop) ≫
              homAction (B := E) _ _) := by
          dsimp only [SimplicialPresheaf.action, F₂]
          congr 1
          change uncurry (𝟙 _ ≫ ((SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).map y.unop x.unop ≫
            (coherentTwoVariableHom E hE).map _ _) ≫ 𝟙 _) = _
          rw [Category.id_comp, Category.comp_id, uncurry_natural_left]
          dsimp only [coherentTwoVariableHom]
          rw [uncurry_curry]
        rw [hAct₁, hAct₂]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
        rintro ⟨⟨f, g⟩, h⟩
        have hm : ∀ {a b c : C} (u : (a ⟶[SSet.{u}] b).obj d) (v : (b ⟶[SSet.{u}] c).obj d),
            (ψ.hom.map a c).app d (cmp u v) =
              cmp ((ψ.hom.map a b).app d u) ((ψ.hom.map b c).app d v) := fun {a b c} u v ↦
          ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.hom.map_comp a b c) d)
            (⟨u, v⟩ : ((a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)).obj d)
        change (ψ.hom.map _ _).app d
            (cmp (x := x.unop.1.unop) (y := y.unop.1.unop) (z := x.unop.2) f
              (cmp (x := y.unop.1.unop) (y := y.unop.2) (z := x.unop.2) h g)) =
          cmp (x := ψ.hom.obj x.unop.1.unop) (y := ψ.hom.obj y.unop.1.unop) (z := ψ.hom.obj x.unop.2)
            ((ψ.hom.map _ _).app d f)
            (cmp (x := ψ.hom.obj y.unop.1.unop) (y := ψ.hom.obj y.unop.2) (z := ψ.hom.obj x.unop.2)
              ((ψ.hom.map _ _).app d h) ((ψ.hom.map _ _).app d g))
        rw [hm, hm])
  have hα : ∀ x : B, simplicialGeometricWeakEquivalences (SimplicialPresheaf.Transformation.mapValue α x) := by
    intro x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    let : IsIso (ψ.hom.map x.unop.1.unop x.unop.2) :=
      isIso_enrichedFunctor_map_of_iso ψ x.unop.1.unop x.unop.2
    exact MorphismProperty.of_isIso _ _
  have hPrism := kanLabelPrism_homotopic hF₁ hF₂ α hα
  have hPre := hPrism.comp_left
    ((SSet.uliftFunctor.{u + 1, u}).map (simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom P)))
  rw [liftedNerve_precomp, liftedNerve_precomp] at hPre
  have hEq₁ : (NativeCoherentOpposite.toOpOpHom P).comp SSet.{u} (kanLabel F₁ hF₁) =
      coherentTwoVariableHom C hC := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (𝟙 _ ≫ (coherentTwoVariableHom C hC).map x y ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
  have hEq₂ : (NativeCoherentOpposite.toOpOpHom P).comp SSet.{u} (kanLabel F₂ hF₂) =
      (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).comp SSet.{u}
        (coherentTwoVariableHom E hE) := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (𝟙 _ ≫ (((SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).map x y ≫
      (coherentTwoVariableHom E hE).map _ _) ≫ 𝟙 _)) ≫ 𝟙 _ = _
    simp
  rwa [hEq₁, hEq₂] at hPre

/-- The swap isomorphism `D.op ⊗ D ≅ D.op.op ⊗ D.op`. -/
private def swapOpProdIso (D : SSet.{u}) : D.op ⊗ D ≅ D.op.op ⊗ D.op :=
  (β_ D.op D) ≪≫ MonoidalCategory.whiskerRightIso (SSet.opFunctorCompOpFunctorIso.app D).symm D.op

/-- Symmetry of the printed Yoneda map: swapping variables identifies `printedYonedaMap D`
with `printedYonedaMap D.op` up to homotopy. -/
private theorem areHomotopic_printedYonedaMap_swap (D : SSet.{u}) :
    AreHomotopic (printedYonedaMap D)
      ((SSet.uliftFunctor.{u + 1, u}).map (swapOpProdIso D).hom ≫ printedYonedaMap D.op) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let N := simplicialNerveFunctor.{u}
  let R := coherentRealization.{u}
  let O := NativeCoherentOpposite.O
  let ψ := rsOpIso D
  have hTwo := areHomotopic_twoVariableHom_of_iso ψ (rsKan D.op)
    (fun a b ↦ rsKan D b.unop a.unop)
  let q' : R.obj (D.op ⊗ D) ⟶ O (realizationSingularCategory D.op) :=
    R.map (swapOpProdIso D).hom ≫ R.map (fst D.op.op D.op) ≫
      printedYonedaOppositeRealization D.op ≫ NativeCoherentOpposite.opHom (rsUnit D.op)
  let x' : R.obj (D.op ⊗ D) ⟶ realizationSingularCategory D.op :=
    R.map (swapOpProdIso D).hom ≫ R.map (snd D.op.op D.op) ≫ rsUnit D.op
  let m : D.op ⊗ D ⟶ N.obj (SimplicialCategoryProduct.obj (O (realizationSingularCategory D.op))
      (realizationSingularCategory D.op)) :=
    coherentRealizationAdjunction.unit.app (D.op ⊗ D) ≫
      N.map (SimplicialCategoryProduct.pair q' x')
  have hSwap : U.map (swapOpProdIso D).hom ≫ printedYonedaMap D.op =
      U.map m ≫ liftedSimplicialNerveMap (coherentTwoVariableHom (realizationSingularCategory D.op) (rsKan D.op)) := by
    dsimp only [printedYonedaMap, m]
    rw [← Category.assoc, ← U.map_comp]
    have hNatU := coherentRealizationAdjunction.unit.naturality (swapOpProdIso D).hom
    change (swapOpProdIso D).hom ≫ coherentRealizationAdjunction.unit.app (D.op.op ⊗ D.op) =
      coherentRealizationAdjunction.unit.app (D.op ⊗ D) ≫
        N.map (R.map (swapOpProdIso D).hom) at hNatU
    rw [hNatU, U.map_comp, Category.assoc, liftedNerve_precomp, printedYonedaLabel_pair]
    rw [U.map_comp, Category.assoc, liftedNerve_precomp]
    congr 1
  have hOrig : printedYonedaMap D =
      U.map m ≫ liftedSimplicialNerveMap
        ((SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom).comp SSet.{u}
          (coherentTwoVariableHom (O (realizationSingularCategory D)) (fun a b ↦ rsKan D b.unop a.unop))) := by
    dsimp only [printedYonedaMap, m]
    rw [U.map_comp, Category.assoc, liftedNerve_precomp, printedYonedaLabel_pair,
      coherentTwoVariableHom_opSwap (realizationSingularCategory D) (rsKan D)]
    congr 1; congr 1
    rw [← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc]
    apply congrArg (fun k : R.obj (D.op ⊗ D) ⟶
      SimplicialCategoryProduct.obj (O (realizationSingularCategory D))
        (realizationSingularCategory D) ↦
      k.comp SSet.{u} (coherentTwoVariableHom (realizationSingularCategory D) (rsKan D)))
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
    · change SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₁ _ _ =
        ((SimplicialCategoryProduct.pair q' x' ≫
          SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom) ≫
          SimplicialCategoryProduct.pair _ _) ≫ SimplicialCategoryProduct.π₁ _ _
      rw [SimplicialCategoryProduct.pair_π₁, Category.assoc, SimplicialCategoryProduct.pair_π₁,
        Category.assoc, SimplicialCategoryProduct.map_π₂,
        ← Category.assoc (SimplicialCategoryProduct.pair q' x'),
        SimplicialCategoryProduct.pair_π₂]
      dsimp only [x']
      have hSnd : (swapOpProdIso D).hom ≫ snd D.op.op D.op = fst D.op D := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← R.map_comp_assoc, hSnd, Category.assoc, rsUnit_rsOpIso]
    · change SimplicialCategoryProduct.pair _ _ ≫ SimplicialCategoryProduct.π₂ _ _ =
        ((SimplicialCategoryProduct.pair q' x' ≫
          SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom ψ.hom) ψ.hom) ≫
          SimplicialCategoryProduct.pair _ _) ≫ SimplicialCategoryProduct.π₂ _ _
      rw [SimplicialCategoryProduct.pair_π₂, Category.assoc, SimplicialCategoryProduct.pair_π₂,
        Category.assoc, ← Category.assoc (SimplicialCategoryProduct.map _ _),
        SimplicialCategoryProduct.map_π₁, Category.assoc,
        ← Category.assoc (SimplicialCategoryProduct.pair q' x'),
        SimplicialCategoryProduct.pair_π₁]
      dsimp only [q']
      have hFst : (swapOpProdIso D).hom ≫ fst D.op.op D.op =
          snd D.op D ≫ (SSet.opFunctorCompOpFunctorIso.app D).inv := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← Category.assoc (R.map (swapOpProdIso D).hom), ← R.map_comp, hFst, R.map_comp]
      simp only [Category.assoc]
      congr 1
      symm
      have hOpComp : NativeCoherentOpposite.opHom (rsUnit D.op) ≫ NativeCoherentOpposite.opHom ψ.hom =
          NativeCoherentOpposite.opHom (rsUnit D.op ≫ ψ.hom) :=
        (NativeCoherentOpposite.enrichedOp.map_comp (rsUnit D.op) ψ.hom).symm
      have hOpComp2 : NativeCoherentOpposite.opHom
          (printedYonedaOppositeRealization D ≫ NativeCoherentOpposite.opHom (rsUnit D)) =
          NativeCoherentOpposite.opHom (printedYonedaOppositeRealization D) ≫
            NativeCoherentOpposite.opHom (NativeCoherentOpposite.opHom (rsUnit D)) :=
        NativeCoherentOpposite.enrichedOp.map_comp _ _
      rw [← Category.assoc (NativeCoherentOpposite.opHom (rsUnit D.op)),
        hOpComp, rsUnit_rsOpIso, hOpComp2, Category.assoc]
      have hNatOp : NativeCoherentOpposite.opHom (NativeCoherentOpposite.opHom (rsUnit D)) ≫
          NativeCoherentOpposite.opOpHom (realizationSingularCategory D) =
          NativeCoherentOpposite.opOpHom (R.obj D) ≫ rsUnit D :=
        NativeCoherentOpposite.involution.hom.naturality (rsUnit D)
      rw [hNatOp]
      have hCancel : (R.map (SSet.opFunctorCompOpFunctorIso.app D).inv ≫
          printedYonedaOppositeRealization D.op ≫
            NativeCoherentOpposite.opHom (printedYonedaOppositeRealization D) ≫
              NativeCoherentOpposite.opOpHom (R.obj D)) ≫ rsUnit D = rsUnit D := by
        have hc : R.map (SSet.opFunctorCompOpFunctorIso.app D).inv ≫
            printedYonedaOppositeRealization D.op ≫
              NativeCoherentOpposite.opHom (printedYonedaOppositeRealization D) ≫
                NativeCoherentOpposite.opOpHom (R.obj D) = 𝟙 (R.obj D) :=
          printedYonedaOppositeRealization_cancel D
        rw [hc]
        exact Category.id_comp (rsUnit D)
      simpa only [Category.assoc] using hCancel
  rw [hOrig, hSwap]
  exact (hTwo.comp_left (U.map m)).symm

/-- Currying preserves homotopy of maps `B ⊗ A ⟶ C` into a quasicategory. -/
private theorem areHomotopic_curry {A B C : SSet.{u}} [C.Quasicategory]
    {f g : A ⟶ (ihom B).obj C} (h : AreHomotopic (uncurry f) (uncurry g)) :
    AreHomotopic f g := by
  let : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory B C
  rw [← curry_uncurry f, ← curry_uncurry g]
  exact (areHomotopic_iff_areLeftHomotopic _ _).2
    ((areLeftHomotopic_curry_iff (uncurry f) (uncurry g)).2
      ((areHomotopic_iff_areLeftHomotopic _ _).1 h))

/-- For any `f : U(D) ⟶ spaces.{u}`, the composite of `printedYonedaEmbedding D` with
`(pre p).app spaces.{u} ≫ spaceColimitFunctor I` (where `I` is the printed Yoneda density index
of `f`) is homotopic to `f`. -/
theorem areHomotopic_yoneda_spaceColimit_density {D : SSet.{u}}
    (f : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ spaces.{u}) :
    let U := SSet.uliftFunctor.{u + 1, u}
    let f' : U.obj D.op.op ⟶ spaces.{u} := U.map (SSet.opFunctorCompOpFunctorIso.app D).hom ≫ f
    let X := SSet.functionSpaceVertexEquiv _ _ f'
    let I := printedYonedaDensityIndex D.op X
    let _ : FunctorToTypes.Small.{u} I := printedYonedaDensityIndex_degreewiseSmall D.op X
    let p : I ⟶ U.obj D.op :=
      PointwiseKanExtension.linkProjection (printedYonedaEmbedding D.op) (SSet.const X)
    AreHomotopic (printedYonedaEmbedding D ≫ (pre p).app spaces.{u} ≫ spaceColimitFunctor I) f := by
  intro U f' X I _ p
  let : FunctorToTypes.Small.{u} I := printedYonedaDensityIndex_degreewiseSmall D.op X
  let eD : U.obj D.op.op ≅ U.obj D := U.mapIso (SSet.opFunctorCompOpFunctorIso.app D)
  have hApex := areHomotopic_apex_transpose (spaceColimitDiagramSection_restriction I)
    (printedYonedaDensityCone D.op X) (fun d ↦ (isColimitDiagram_functorSpaces_iff _).1
      (isColimitDiagram_printedYonedaDensityCone D.op X) d)
  rw [colimitFunctorFromSection_spaceColimitDiagramSection I] at hApex
  have hConeApex : colimitConeApex (printedYonedaDensityCone D.op X) = X := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ printedYonedaDensityCone D.op X) = X
    rw [printedYonedaDensityCone_apex]
    exact SSet.yonedaEquiv_const X
  rw [hConeApex, Equiv.symm_apply_apply, printedYonedaDensityCone_diagram] at hApex
  have hSwapFun : AreHomotopic
      (printedYonedaEmbedding D ≫ (pre p).app spaces.{u})
      (eD.inv ≫ transposeFamily (p ≫ printedYonedaEmbedding D.op)) := by
    apply areHomotopic_curry
    have hL : uncurry (printedYonedaEmbedding D ≫ (pre p).app spaces.{u}) =
        ((p ▷ U.obj D) ≫ (CategoryTheory.Functor.LaxMonoidal.μ U D.op D)) ≫ printedYonedaMap D := by
      rw [uncurry_pre_app, printedYonedaEmbedding, uncurry_curry, Category.assoc]
    have hR : uncurry (eD.inv ≫ transposeFamily (p ≫ printedYonedaEmbedding D.op)) =
        ((p ▷ U.obj D) ≫ (CategoryTheory.Functor.LaxMonoidal.μ U D.op D)) ≫
          (U.map (swapOpProdIso D).hom ≫ printedYonedaMap D.op) := by
      rw [uncurry_natural_left, transposeFamily, uncurry_curry, uncurry_natural_left,
        printedYonedaEmbedding, uncurry_curry]
      simp only [← Category.assoc]
      have hRearr : (((I ◁ eD.inv) ≫ (β_ I (U.obj D.op.op)).hom) ≫ (U.obj D.op.op ◁ p)) ≫
          CategoryTheory.Functor.LaxMonoidal.μ U D.op.op D.op =
          ((p ▷ U.obj D) ≫ CategoryTheory.Functor.LaxMonoidal.μ U D.op D) ≫
            U.map (swapOpProdIso D).hom := by
        have hStep1 : ((I ◁ eD.inv) ≫ (β_ I (U.obj D.op.op)).hom) ≫ (U.obj D.op.op ◁ p) =
            (p ▷ U.obj D) ≫ (β_ (U.obj D.op) (U.obj D)).hom ≫ (eD.inv ▷ U.obj D.op) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hStep1, Category.assoc, Category.assoc, Category.assoc]
        congr 1
        have hSwapDef : (swapOpProdIso D).hom =
            (β_ D.op D).hom ≫ ((SSet.opFunctorCompOpFunctorIso.app D).inv ▷ D.op) := rfl
        have hBraidU : CategoryTheory.Functor.LaxMonoidal.μ U D.op D ≫ U.map (β_ D.op D).hom =
            (β_ (U.obj D.op) (U.obj D)).hom ≫ CategoryTheory.Functor.LaxMonoidal.μ U D D.op := by
          rw [← cancel_mono (CategoryTheory.Functor.Monoidal.μIso U D D.op).inv]
          apply CartesianMonoidalCategory.hom_ext
          · simp [Category.assoc, CategoryTheory.Functor.Monoidal.μ_snd, ← U.map_comp]
          · simp [Category.assoc, CategoryTheory.Functor.Monoidal.μ_fst, ← U.map_comp]
        rw [hSwapDef, U.map_comp, ← Category.assoc (CategoryTheory.Functor.LaxMonoidal.μ U D.op D),
          hBraidU, Category.assoc]
        congr 1
        exact CategoryTheory.Functor.LaxMonoidal.μ_natural_left U
          (SSet.opFunctorCompOpFunctorIso.app D).inv D.op
      rw [hRearr, Category.assoc]
    rw [hL, hR]
    exact (areHomotopic_printedYonedaMap_swap D).comp_left _
  have hStep : AreHomotopic
      (printedYonedaEmbedding D ≫ (pre p).app spaces.{u} ≫ spaceColimitFunctor I)
      (eD.inv ≫ transposeFamily (p ≫ printedYonedaEmbedding D.op) ≫ spaceColimitFunctor I) := by
    rw [← Category.assoc, ← Category.assoc]
    exact hSwapFun.comp_right (spaceColimitFunctor I)
  have hApex' : AreHomotopic
      (eD.inv ≫ f')
      (eD.inv ≫ transposeFamily (p ≫ printedYonedaEmbedding D.op) ≫ spaceColimitFunctor I) :=
    hApex.comp_left eD.inv
  have hEf : eD.inv ≫ f' = f := eD.inv_hom_id_assoc f
  rw [hEf] at hApex'
  exact hStep.trans hApex'.symm

/-! ### Section 4: HTT Proposition 6.1.5.2 for spaces, presheaves, and ∞-topoi -/

/-- `spaces.{u}` admits all `u`-small colimits. -/
theorem universalProperty_admitsSmallColimits_spaces :
    PresheafUniversalProperty.AdmitsSmallColimits spaces.{u} :=
  fun {_} _ d ↦ exists_colimitDiagram_spaces d

/-- `printedPresheaves A` admits all `u`-small colimits. -/
theorem universalProperty_admitsSmallColimits_printedPresheaves (A : SSet.{u}) :
    PresheafUniversalProperty.AdmitsSmallColimits (printedPresheaves A) :=
  fun {_} _ d ↦ exists_colimitDiagram_functorSimplicialSet d
    (fun _ ↦ exists_colimitDiagram_spaces _)

private theorem pre_app_evalAtVertex {I J C : SSet.{v}} (p : I ⟶ J) (i : I _⦋0⦌) :
    (pre p).app C ≫ evalAtVertex i C = evalAtVertex (p.app (op ⦋0⦌) i) C := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f
  change ((pre p).app C ≫ evalAtVertex i C).app d f = _
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv f, ← SSet.yonedaEquiv_comp,
    ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [← Category.assoc, comp_evalAtVertex, comp_evalAtVertex, uncurry_pre_app, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.const_comp]
  · simp

private theorem isLeftExact_pre_spaces {I J : SSet.{u + 1}} (p : I ⟶ J) :
    IsLeftExact ((pre p).app spaces.{u}) := by
  let : ((ihom I).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory I spaces.{u}
  let : ((ihom J).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory J spaces.{u}
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (FunctorFilteredColimits.admitsFiniteLimits_functor J spaces.{u}
      admitsFiniteColimits_op_spaces) _).2 fun K _ q hq ↦ ?_
  refine (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
    admitsFiniteColimits_op_spaces (q ≫ (pre p).app spaces.{u})).2 fun i ↦ ?_
  rw [Category.assoc, pre_app_evalAtVertex]
  exact (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
    admitsFiniteColimits_op_spaces q).1 hq (p.app (op ⦋0⦌) i)

private theorem preservesSmallColimits_pre_spaces {I J : SSet.{u + 1}} (p : I ⟶ J) :
    PresheafUniversalProperty.PreservesSmallColimits ((pre p).app spaces.{u}) := by
  intro K _ q hq
  refine (isColimitDiagram_functorSpaces_iff (q ≫ (pre p).app spaces.{u})).2 fun i ↦ ?_
  rw [Category.assoc, pre_app_evalAtVertex]
  exact (isColimitDiagram_functorSpaces_iff q).1 hq (p.app (op ⦋0⦌) i)

private theorem isLeftExact_evalAtVertex_spaces {S : SSet.{u + 1}} (s : S _⦋0⦌) :
    IsLeftExact (evalAtVertex s spaces.{u}) := by
  let : ((ihom S).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory S spaces.{u}
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (FunctorFilteredColimits.admitsFiniteLimits_functor S spaces.{u}
      admitsFiniteColimits_op_spaces) _).2 fun K _ q hq ↦ ?_
  exact (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
    admitsFiniteColimits_op_spaces q).1 hq s

private theorem preservesSmallColimits_evalAtVertex_spaces {S : SSet.{u + 1}} (s : S _⦋0⦌) :
    PresheafUniversalProperty.PreservesSmallColimits (evalAtVertex s spaces.{u}) :=
  fun {_} _ q hq ↦ (isColimitDiagram_functorSpaces_iff q).1 hq s

/-- **HTT Proposition 6.1.5.2 (spaces target).** If `D` is a small quasicategory admitting finite
limits and `F : printedPresheaves D ⟶ spaces.{u}` preserves small colimits and restricts along
`printedYonedaEmbedding D` to a left exact functor, then `F` is left exact. -/
theorem isLeftExact_of_yoneda_spaces {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {F : printedPresheaves D ⟶ spaces.{u}}
    (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (hlex : IsLeftExact (printedYonedaEmbedding D ≫ F)) :
    IsLeftExact F := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let f := printedYonedaEmbedding D ≫ F
  let f' : U.obj D.op.op ⟶ spaces.{u} := U.map (SSet.opFunctorCompOpFunctorIso.app D).hom ≫ f
  let X := SSet.functionSpaceVertexEquiv _ _ f'
  let I := printedYonedaDensityIndex D.op X
  let : FunctorToTypes.Small.{u} I := printedYonedaDensityIndex_degreewiseSmall D.op X
  let p : I ⟶ U.obj D.op :=
    PointwiseKanExtension.linkProjection (printedYonedaEmbedding D.op) (SSet.const X)
  have hI : IsFiltered I := isFiltered_printedYonedaDensityIndex_of_isLeftExact hD f hlex
  let G : printedPresheaves D ⟶ spaces.{u} := (pre p).app spaces.{u} ≫ spaceColimitFunctor I
  have hG_lex : IsLeftExact G := by
    have hColim : IsLeftExact (spaceColimitFunctor I) := by
      rw [← FunctorFilteredColimits.colimitFunctorFromSection_spacesLeftExactColimit I hI]
      exact (FunctorFilteredColimits.spacesLeftExactColimit I hI).leftExact
    exact (isLeftExact_pre_spaces p).comp hColim
  have hG_colim : PresheafUniversalProperty.PreservesSmallColimits G :=
    fun {_} _ q hq ↦ preservesSmallColimits_spaceColimitFunctor I (q ≫ (pre p).app spaces.{u})
      (preservesSmallColimits_pre_spaces p q hq)
  have hHom : AreHomotopic (printedYonedaEmbedding D ≫ G) (printedYonedaEmbedding D ≫ F) :=
    areHomotopic_yoneda_spaceColimit_density f
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (printedPresheaves D)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj D)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let Ccol := PresheafUniversalProperty.colimitPreservingFunctors D spaces.{u}
  let : (Ccol : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hEq : SimplicialMap.IsCategoricalEquivalence
      (PresheafUniversalProperty.yonedaRestriction D spaces.{u}) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction D
        universalProperty_admitsSmallColimits_spaces)
  let mkV (H : printedPresheaves D ⟶ spaces.{u})
      (hH : PresheafUniversalProperty.PreservesSmallColimits H) : (Ccol : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv _ _ H, (mem_fullSubcategory_obj_zero _ _).2 (by
      have hv : (SSet.functionSpaceVertexEquiv (printedPresheaves D) spaces.{u}).symm
          (SSet.HomotopyCategory.objEquiv (HomotopyCategory.mk
            (SSet.functionSpaceVertexEquiv (printedPresheaves D) spaces.{u} H))) = H :=
        Equiv.symm_apply_apply _ H
      show PresheafUniversalProperty.PreservesSmallColimits _
      rw [hv]
      exact hH)⟩
  have hMapV (H : printedPresheaves D ⟶ spaces.{u})
      (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
      (PresheafUniversalProperty.yonedaRestriction D spaces.{u}).app (op ⦋0⦌) (mkV H hH) =
        SSet.functionSpaceVertexEquiv _ _ (printedYonedaEmbedding D ≫ H) := by
    change ((pre (printedYonedaEmbedding D)).app spaces.{u}).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv _ _ H) = _
    rw [← functionSpaceVertexEquiv_pre]
  obtain ⟨eRestr⟩ := hHom
  have hRestrIso : HomotopyCategory.mk
      ((PresheafUniversalProperty.yonedaRestriction D spaces.{u}).app (op ⦋0⦌) (mkV G hG_colim)) ≅
      HomotopyCategory.mk
        ((PresheafUniversalProperty.yonedaRestriction D spaces.{u}).app (op ⦋0⦌) (mkV F hF)) := by
    rw [hMapV G hG_colim, hMapV F hF]
    exact eqToIso (congrArg HomotopyCategory.mk
        (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm) ≪≫
      eRestr ≪≫
      eqToIso (congrArg HomotopyCategory.mk
        (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _))
  obtain ⟨ff⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1 hEq).1.ordinary
  have hIsoCol : HomotopyCategory.mk (mkV G hG_colim) ≅ HomotopyCategory.mk (mkV F hF) :=
    ff.preimageIso hRestrIso
  have hGF : AreHomotopic G F := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨(mapHomotopyCategory Ccol.ι).mapIso hIsoCol⟩
  exact IsLeftExact.of_homotopic hG_lex hGF

/-- **HTT Proposition 6.1.5.2 (printed presheaf target).** -/
theorem isLeftExact_of_yoneda_printedPresheaves {D E : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {F : printedPresheaves D ⟶ printedPresheaves E}
    (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (hlex : IsLeftExact (printedYonedaEmbedding D ≫ F)) :
    IsLeftExact F := by
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (FunctorFilteredColimits.admitsFiniteLimits_functor _ spaces.{u}
      admitsFiniteColimits_op_spaces) F).2 fun K _ q hq ↦ ?_
  refine (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
    admitsFiniteColimits_op_spaces (q ≫ F)).2 fun e ↦ ?_
  have hFe_colim : PresheafUniversalProperty.PreservesSmallColimits
      (F ≫ evalAtVertex e spaces.{u}) :=
    fun {_} _ c hc ↦ preservesSmallColimits_evalAtVertex_spaces e (c ≫ F) (hF c hc)
  have hFe_lex : IsLeftExact (printedYonedaEmbedding D ≫ (F ≫ evalAtVertex e spaces.{u})) := by
    rw [← Category.assoc]
    exact hlex.comp (isLeftExact_evalAtVertex_spaces e)
  have hFe : IsLeftExact (F ≫ evalAtVertex e spaces.{u}) :=
    isLeftExact_of_yoneda_spaces hD hFe_colim hFe_lex
  rw [Category.assoc]
  exact hFe.isLimitDiagram_postcomp inferInstance hq

/-- Universe lift preserves and reflects `IsLeftExact`. -/
theorem isLeftExact_ulift_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftExact ((SSet.uliftFunctor.{v, u}).map f) ↔ IsLeftExact f := by
  unfold IsLeftExact
  rw [isKappaLeftExact_iff_op, isKappaLeftExact_iff_op]
  have hNat : SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) =
      (uliftOpIso.{u, v} A).hom ≫ (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) ≫
        (uliftOpIso.{u, v} B).inv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hLift : IsKappaRightExact ((SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f))
        Cardinal.aleph0.{max u v} ↔
      IsKappaRightExact (SSet.opFunctor.map f) Cardinal.aleph0.{u} := by
    have h1 := isKappaRightExact_lift_iff.{max u v, u, v}
      ((SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f)) Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h1
    exact h1.trans (isKappaRightExact_ulift_iff (SSet.opFunctor.map f) Cardinal.aleph0.{u})
  constructor
  · intro hf
    let : ((SSet.uliftFunctor.{v, u}).obj A).op.Quasicategory := hf.1
    let : ((SSet.uliftFunctor.{v, u}).obj B).op.Quasicategory := hf.2.1
    let : ((SSet.uliftFunctor.{v, u}).obj A.op).Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} A)
    let : ((SSet.uliftFunctor.{v, u}).obj B.op).Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} B)
    rw [← hLift]
    have hEq : (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) =
        (uliftOpIso.{u, v} A).inv ≫ SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) ≫
          (uliftOpIso.{u, v} B).hom := by
      rw [hNat]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hEq]
    exact (isKappaRightExact_of_isIso hf.2.2.1 (uliftOpIso.{u, v} A).inv).comp
      (hf.comp (isKappaRightExact_of_isIso hf.2.2.1 (uliftOpIso.{u, v} B).hom))
  · intro hf
    let : A.op.Quasicategory := hf.1
    let : B.op.Quasicategory := hf.2.1
    let : ((SSet.uliftFunctor.{v, u}).obj A.op).Quasicategory :=
      (quasicategory_ulift_iff A.op).2 inferInstance
    let : ((SSet.uliftFunctor.{v, u}).obj B.op).Quasicategory :=
      (quasicategory_ulift_iff B.op).2 inferInstance
    let : ((SSet.uliftFunctor.{v, u}).obj A).op.Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} A).symm
    let : ((SSet.uliftFunctor.{v, u}).obj B).op.Quasicategory :=
      quasicategory_of_iso (uliftOpIso.{u, v} B).symm
    have hf' := hLift.2 hf
    rw [hNat]
    exact (isKappaRightExact_of_isIso hf'.2.2.1 (uliftOpIso.{u, v} A).hom).comp
      (hf'.comp (isKappaRightExact_of_isIso hf'.2.2.1 (uliftOpIso.{u, v} B).inv))

/-- **HTT Proposition 6.1.5.2 (ambient presheaf target).** -/
theorem isLeftExact_of_yoneda_presheaves {D E : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op)
    {F : PresheafAmbient.presheaves.{u, v} D ⟶ PresheafAmbient.presheaves.{u, v} E}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hlex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F)) :
    IsLeftExact F := by
  let F₀ : printedPresheaves D ⟶ printedPresheaves E :=
    fullyFaithfulSSetULift.{u + 1, v}.preimage F
  have hF₀_eq : PresheafAmbient.ambientLift.{u, v}.map F₀ = F :=
    fullyFaithfulSSetULift.{u + 1, v}.map_preimage F
  rw [← hF₀_eq] at hF hlex ⊢
  rw [isLeftExact_ulift_iff]
  have hF₀_colim : PresheafUniversalProperty.PreservesSmallColimits F₀ := by
    intro K _ q hq
    let : FunctorToTypes.Small.{u} (PresheafAmbient.ambientLift.{u, v}.obj K) :=
      IndAmbient.small_lift K
    have hLift : IndAmbient.liftCone.{u + 1, v} (q ≫ F₀) =
        IndAmbient.liftCone.{u + 1, v} q ≫ PresheafAmbient.ambientLift.{u, v}.map F₀ := by
      unfold IndAmbient.liftCone
      rw [Category.assoc, Functor.map_comp]
    apply (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} (q ≫ F₀)).1
    rw [hLift]
    exact hF (IndAmbient.liftCone.{u + 1, v} q)
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} q).2 hq)
  have hF₀_lex : IsLeftExact (printedYonedaEmbedding D ≫ F₀) := by
    rw [← isLeftExact_ulift_iff.{u + 1, v}, Functor.map_comp]
    exact hlex
  exact isLeftExact_of_yoneda_printedPresheaves hD hF₀_colim hF₀_lex

private theorem admitsFiniteColimits_op_ulift {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{v, u}).obj D).op := by
  let U := SSet.uliftFunctor.{v, u}
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 inferInstance
  let : (U.obj D).op.Quasicategory := HigherToposTheory.quasicategory_op
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun m ↦ by
    have : Finite (K.obj m) := inferInstance
    let : Fintype (K.obj m) := Fintype.ofFinite (K.obj m)
    exact Small.mk' ((Fintype.equivFin (K.obj m)).trans Equiv.ulift.{u}.symm)
  let J : SSet.{u} := FunctorToTypes.shrink.{u} K
  let e := IndAmbient.shrinkLiftIso.{u, v} K
  have hJfin : J.Finite := by
    have hUJ : (U.obj J).Finite := by
      rw [← isKappaSmall_aleph0_iff.{max u v, u}]
      exact ((isKappaSmall_aleph0_iff.{max u v, u} K).2 hK).of_mono e.hom
    rw [← isKappaSmall_aleph0_iff.{max u v, u}] at hUJ
    rw [← isKappaSmall_aleph0_iff.{u, u}]
    exact (isKappaSmall_ulift_iff.{u, v, u} J Cardinal.aleph0.{u}).1 hUJ
  let : J.Finite := hJfin
  let p₀ : J ⟶ D.op := fullyFaithfulSSetULift.{u, v}.preimage (e.hom ≫ p ≫ (uliftOpIso.{u, v} D).hom)
  have hp₀ : U.map p₀ = e.hom ≫ p ≫ (uliftOpIso.{u, v} D).hom :=
    fullyFaithfulSSetULift.{u, v}.map_preimage _
  obtain ⟨q₀, hq₀_base, hq₀_colim⟩ := hD J p₀
  let q : simplicialRightCone K ⟶ (U.obj D).op :=
    simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, v} q₀ ≫ (uliftOpIso.{u, v} D).inv
  have hq_base : simplicialRightConeDiagram.app K ≫ q = p := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality e.inv, Category.assoc,
      ← Category.assoc (simplicialRightConeDiagram.app _), IndAmbient.liftCone_diagram]
    change e.inv ≫ U.map (simplicialJoinInl J Δ[0] ≫ q₀) ≫ (uliftOpIso.{u, v} D).inv = p
    rw [hq₀_base, hp₀, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  have hq_colim : IsColimitDiagram q := by
    have h1 : IsColimitDiagram (IndAmbient.liftCone.{u, v} q₀) :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, v} q₀).2 hq₀_colim
    have h2 : IsColimitDiagram (simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, v} q₀) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) (IndAmbient.liftCone.{u, v} q₀)).1 h1
    rw [show q = (simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, v} q₀) ≫
      (uliftOpIso.{u, v} D).inv from (Category.assoc _ _ _).symm]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (uliftOpIso.{u, v} D).inv) _).2 h2
  exact ⟨q, hq_base, hq_colim⟩

private theorem areHomotopic_of_isEquivalenceCylinder {A B : SSet.{u}} [B.Quasicategory]
    (E : A ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hE : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E) :
    AreHomotopic (SSet.ι₀ ≫ E) (SSet.ι₁ ≫ E) := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  apply (areHomotopic_iff_exists_equivalenceEdge _ _).2
  refine ⟨SSet.yonedaEquiv (curry E), ?_, ?_, hE⟩
  · rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    apply (SSet.functionSpaceVertexEquiv A B).symm.injective
    rw [Equiv.symm_apply_apply]
    change (SSet.functionSpaceVertexEquiv A B).symm
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ curry E)) = SSet.ι₀ ≫ E
    rw [functionSpaceVertexEquiv_symm_eq_lift, Equiv.symm_apply_apply,
      uncurry_natural_left, uncurry_curry, ← Category.assoc]
    congr 1
  · rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    apply (SSet.functionSpaceVertexEquiv A B).symm.injective
    rw [Equiv.symm_apply_apply]
    change (SSet.functionSpaceVertexEquiv A B).symm
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ curry E)) = SSet.ι₁ ≫ E
    rw [functionSpaceVertexEquiv_symm_eq_lift, Equiv.symm_apply_apply,
      uncurry_natural_left, uncurry_curry, ← Category.assoc]
    congr 1

/-- For a reflective localization `L ⊣ R` (`R` fully faithful), the counit gives `R ≫ L ~ 𝟙 Y`. -/
theorem areHomotopic_right_comp_left_id {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    AreHomotopic (R ≫ L) (𝟙 Y) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj.op
  have hε : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder ηop.opCounit.h := by
    simpa only [id_whiskerRight, Category.id_comp] using
      ηop.isEquivalenceCylinder_whisker_opCounit hηop hR (𝟙 Y)
  have h := areHomotopic_of_isEquivalenceCylinder ηop.opCounit.h hε
  rwa [ηop.opCounit.h₀, ηop.opCounit.h₁] at h

/-- **HTT Proposition 6.1.5.2 (∞-topos target).** Let `D` be a small ∞-category admitting finite
limits (`AdmitsFiniteColimits D.op`), and let `Y` be an ∞-topos (`IsInfinityTopos.{u, v} Y`).
If `F : PresheafAmbient.presheaves.{u, v} D ⟶ Y` preserves `u`-small colimits and
`PresheafAmbient.yoneda.{u, v} D ≫ F` is left exact, then `F` is left exact. -/
theorem isLeftExact_of_yoneda_isInfinityTopos {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) {F : PresheafAmbient.presheaves.{u, v} D ⟶ Y}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hlex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F)) :
    IsLeftExact F := by
  have hYColim : PresheafAmbient.AdmitsSmallColimits.{u} Y := hY.admitsSmallColimits
  obtain ⟨E, _, L, R, adj, hR, hL, _, _⟩ := hY
  let PD := PresheafAmbient.presheaves.{u, v} D
  let PE := PresheafAmbient.presheaves.{u, v} E
  let D' := PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)
  let : PD.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 (functorSimplicialSet_quasicategory _ _)
  let : PE.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves E)).2 (functorSimplicialSet_quasicategory _ _)
  let : D'.Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D).2 inferInstance)
  let : ((ihom PD).obj PE).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D').obj PE).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom PD).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D').obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hRL : AreHomotopic (R ≫ L) (𝟙 Y) := areHomotopic_right_comp_left_id adj hR
  -- Step 1: Extend `yoneda D ≫ F ≫ R` to a colimit-preserving `Ftilde : P(D) ⟶ P(E)`.
  have hEqPE : SimplicialMap.IsCategoricalEquivalence
      (PresheafAmbient.yonedaRestriction.{u, v} D PE) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction D
        (admitsSmallColimits_presheaves E))
  let CcolPE := PresheafAmbient.colimitPreservingFunctors.{u, v} D PE
  let : (CcolPE : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  have hEss : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, v} D PE)).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hEqPE).2
  obtain ⟨v0, ⟨e0⟩⟩ := hEss.mem_essImage
    (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv D' PE
      (PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R)))
  induction v0 using HomotopyCategory.rec with
  | mk v0 =>
    let Ftilde : PD ⟶ PE := (SSet.functionSpaceVertexEquiv PD PE).symm v0.val
    have hFtilde_colim : PresheafAmbient.PreservesSmallColimits.{u} Ftilde :=
      (mem_fullSubcategory_obj_zero _ _).1 v0.property
    have hFtilde_restr : AreHomotopic (PresheafAmbient.yoneda.{u, v} D ≫ Ftilde)
        (PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R) := by
      have hv : (PresheafAmbient.yonedaRestriction.{u, v} D PE).app (op ⦋0⦌) v0 =
          SSet.functionSpaceVertexEquiv D' PE (PresheafAmbient.yoneda.{u, v} D ≫ Ftilde) := by
        change ((pre (PresheafAmbient.yoneda.{u, v} D)).app PE).app (op ⦋0⦌) v0.val = _
        rw [← Equiv.apply_symm_apply (SSet.functionSpaceVertexEquiv PD PE) v0.val,
          ← functionSpaceVertexEquiv_pre]
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨eqToIso (congrArg HomotopyCategory.mk hv.symm) ≪≫ e0⟩
    -- Step 2: `yoneda D ≫ F ≫ R` is left exact because `R` is a right adjoint.
    let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
      (quasicategory_ulift_iff D).2 inferInstance
    have hD'_lim : AdmitsFiniteColimits D'.op :=
      admitsFiniteColimits_op_ulift (admitsFiniteColimits_op_ulift hD)
    have hFR_lex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R) := by
      refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD'_lim _).2 fun K _ q hq ↦ ?_
      have h1 : IsLimitDiagram (q ≫ PresheafAmbient.yoneda.{u, v} D ≫ F) :=
        hlex.isLimitDiagram_postcomp inferInstance hq
      have h2 : IsLimitDiagram ((q ≫ PresheafAmbient.yoneda.{u, v} D ≫ F) ≫ R) :=
        adj.isLimitDiagram_comp _ h1
      simpa only [Category.assoc] using h2
    -- Step 3: `Ftilde` is left exact by `isLeftExact_of_yoneda_presheaves`.
    have hFtilde_lex : IsLeftExact Ftilde :=
      isLeftExact_of_yoneda_presheaves hD hFtilde_colim
        (IsLeftExact.of_homotopic hFR_lex hFtilde_restr.symm)
    -- Step 4: `Ftilde ≫ L` is left exact, preserves small colimits, and agrees with `F` on `D`.
    have hFL_lex : IsLeftExact (Ftilde ≫ L) := hFtilde_lex.comp hL
    have hFL_colim : PresheafAmbient.PreservesSmallColimits.{u} (Ftilde ≫ L) :=
      fun {_} _ q hq ↦ adj.isColimitDiagram_comp (q ≫ Ftilde) (hFtilde_colim q hq)
    have hFL_restr : AreHomotopic (PresheafAmbient.yoneda.{u, v} D ≫ (Ftilde ≫ L))
        (PresheafAmbient.yoneda.{u, v} D ≫ F) := by
      have h1 : AreHomotopic ((PresheafAmbient.yoneda.{u, v} D ≫ Ftilde) ≫ L)
          ((PresheafAmbient.yoneda.{u, v} D ≫ F ≫ R) ≫ L) :=
        hFtilde_restr.comp_right L
      have h2 : AreHomotopic ((PresheafAmbient.yoneda.{u, v} D ≫ F) ≫ (R ≫ L))
          ((PresheafAmbient.yoneda.{u, v} D ≫ F) ≫ 𝟙 Y) :=
        hRL.comp_left (PresheafAmbient.yoneda.{u, v} D ≫ F)
      simp only [Category.assoc, Category.comp_id] at h1 h2 ⊢
      exact h1.trans h2
    -- Step 5: Full faithfulness of `yonedaRestriction D Y` gives `Ftilde ≫ L ~ F`.
    have hEqY : SimplicialMap.IsCategoricalEquivalence
        (PresheafAmbient.yonedaRestriction.{u, v} D Y) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (PresheafAmbient.categoricalEquivalences_yonedaRestriction D hYColim)
    let CcolY := PresheafAmbient.colimitPreservingFunctors.{u, v} D Y
    let : (CcolY : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
    let mkVY (H : PD ⟶ Y) (hH : PresheafAmbient.PreservesSmallColimits.{u} H) :
        (CcolY : SSet.{max (u + 1) v}) _⦋0⦌ :=
      ⟨SSet.functionSpaceVertexEquiv PD Y H, (mem_fullSubcategory_obj_zero _ _).2 (by
        have hv : (SSet.functionSpaceVertexEquiv PD Y).symm
            (SSet.HomotopyCategory.objEquiv (HomotopyCategory.mk
              (SSet.functionSpaceVertexEquiv PD Y H))) = H :=
          Equiv.symm_apply_apply _ H
        show PresheafAmbient.PreservesSmallColimits.{u} _
        rw [hv]
        exact hH)⟩
    have hMapVY (H : PD ⟶ Y) (hH : PresheafAmbient.PreservesSmallColimits.{u} H) :
        (PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) (mkVY H hH) =
          SSet.functionSpaceVertexEquiv D' Y (PresheafAmbient.yoneda.{u, v} D ≫ H) := by
      change ((pre (PresheafAmbient.yoneda.{u, v} D)).app Y).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv PD Y H) = _
      rw [← functionSpaceVertexEquiv_pre]
    obtain ⟨eY⟩ := hFL_restr
    have hRestrIsoY : HomotopyCategory.mk
        ((PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) (mkVY (Ftilde ≫ L) hFL_colim)) ≅
        HomotopyCategory.mk
          ((PresheafAmbient.yonedaRestriction.{u, v} D Y).app (op ⦋0⦌) (mkVY F hF)) := by
      rw [hMapVY (Ftilde ≫ L) hFL_colim, hMapVY F hF]
      exact eqToIso (congrArg HomotopyCategory.mk
          (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm) ≪≫
        eY ≪≫
        eqToIso (congrArg HomotopyCategory.mk
          (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _))
    obtain ⟨ffY⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1 hEqY).1.ordinary
    have hIsoY : HomotopyCategory.mk (mkVY (Ftilde ≫ L) hFL_colim) ≅
        HomotopyCategory.mk (mkVY F hF) :=
      ffY.preimageIso hRestrIsoY
    have hFLF : AreHomotopic (Ftilde ≫ L) F := by
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨(mapHomotopyCategory CcolY.ι).mapIso hIsoY⟩
    exact IsLeftExact.of_homotopic hFL_lex hFLF

end

end HigherToposTheory
