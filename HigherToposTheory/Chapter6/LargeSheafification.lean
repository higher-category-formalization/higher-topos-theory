module

public import HigherToposTheory.Chapter6.LargeSheafTopoi
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.ProductPreservingPresheaves
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter6.LargeSheafTopoi
import all HigherToposTheory.Chapter6.LargeUniverseToposSheaves
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter5.ConeMorphisms
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter5.SmallSetLocalizations
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions

/-!
# Sheafification for sheaves of large spaces

Let `X` be an ∞-topos in the universe `u`, and let `Ŝ` be the ∞-category of spaces in the universe
`u + 1`. This module proves clauses (1) and (2) of [HTT Lemma
6.3.5.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=650) (April 9, 2017, printed p. 632):
the inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` admits a left exact left adjoint `L`
(`exists_leftExact_leftAdjoint_largeSheaves_ι`), and if every value of a presheaf `F` is
essentially small, then so is every value of `LF` (`hasEssentiallySmallValues_sheafification`).

## The proof

The source obtains `L` from Lemma 5.5.4.19 and its left exactness from Proposition 6.1.5.2. Here
the existence of `L` is proved differently. A presheaf `F : Xᵒᵖ ⟶ Ŝ` is a sheaf when it carries the
`u`-small colimit diagrams of `X` to limit diagrams. Up to isomorphism of shapes these diagrams
form a `(u + 1)`-small collection `R` (`smallColimitDiagrams`). Let `S` be the `(u + 1)`-small set
of comparison maps `colim (y ∘ p) ⟶ y (p ∞)` for the diagrams `p` in `R`, where `y` is the Yoneda
embedding. By the Yoneda lemma for cocones, a presheaf is `S`-local exactly when it is a sheaf
(`isLocal_iff_preservesSmallLimits`). The `S`-local presheaves form a reflective subcategory by HTT
Proposition 5.5.4.15 (3), since `Fun(Xᵒᵖ, Ŝ)` is presentable in the universe `u + 1`.

The left adjoint `L` preserves colimits and its composite with the Yoneda embedding is the
embedding `X ⟶ Shv_{Ŝ}(X)`, which is left exact. Since `Shv_{Ŝ}(X)` is an ∞-topos (Remark
6.3.5.17), `L` is left exact by Proposition 6.1.5.2, as in the source.

For clause (2), the source argues with Proposition 6.1.3.6 and colimits of representables. Here
`X` is presented as a left exact localization `L₀ : P(C) ⟶ X` of presheaves on a small ∞-category
`C`, as in Remark 6.3.5.17. Both `L` and the composite of the restriction along
`C ⟶ P(C) ⟶ X` with the left adjoint `L̂` of the restriction `Shv_{Ŝ}(X) ⟶ Fun(P(C)ᵒᵖ, Ŝ)` preserve
colimits, and they agree on representables. So they agree. If `F` has essentially small values,
its restriction to `C` is equivalent to a presheaf `F₀` of small spaces, and `L̂ F₀` is the
representable sheaf on `L₀ F₀`. Its values are mapping spaces of `X`, which are essentially small.

Clause (3) of the lemma, on essentially small homotopy fibers, is not proved here.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.LargeUniverseToposSheaves

noncomputable section

open ProductPreservingPresheaves LocalEquivalences

set_option backward.isDefEq.respectTransparency false

/-- The `u`-small colimit diagrams of `X`, as diagrams in the universe lift of `X`. Their shapes are
lifted from simplicial sets in the universe `u`, so that the collection is `(u + 1)`-small. -/
def smallColimitDiagrams (X : SSet.{u + 1}) :
    DiagramCollection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) :=
  {x | ∃ (K₀ : SSet.{u}) (p : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ X),
    IsColimitDiagram p ∧ x = ⟨_, IndAmbient.liftCone.{u + 1, u + 2} p⟩}

instance small_smallColimitDiagrams (X : SSet.{u + 1}) : Small.{u + 1} (smallColimitDiagrams X) := by
  let g : (Σ K₀ : SSet.{u}, (simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ⟶ X)) →
      Σ K : SSet.{u + 2}, (simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X) :=
    fun a ↦ ⟨_, IndAmbient.liftCone.{u + 1, u + 2} a.2⟩
  have h : smallColimitDiagrams X ⊆ Set.range g := by
    rintro _ ⟨K₀, p, -, rfl⟩
    exact ⟨⟨K₀, p⟩, rfl⟩
  exact small_subset h

private theorem small_liftLift (K₀ : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) :=
  fun _ ↦ small_of_injective (f := fun x ↦ x.down.down)
    (ULift.down_injective.comp ULift.down_injective)

private theorem small_liftLift_succ (K₀ : SSet.{u}) :
    FunctorToTypes.Small.{u + 1} ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj K₀)) :=
  fun d ↦ by
    have := small_liftLift K₀ d
    exact Small.mk' ((equivShrink _).trans Equiv.ulift.{u + 1}.symm)

private theorem small_op' {K : SSet.{u + 2}} (hK : FunctorToTypes.Small.{u} K) :
    FunctorToTypes.Small.{u} K.op :=
  fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))

/-- A `u`-small simplicial set of the universe `u + 2` is isomorphic to the double universe lift of
a simplicial set of the universe `u`. -/
private def liftLiftShrinkIso (K : SSet.{u + 2}) [FunctorToTypes.Small.{u} K] :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} K)) ≅ K :=
  NatIso.ofComponents
    (fun d ↦ (Equiv.ulift.trans (Equiv.ulift.trans (equivShrink (K.obj d)).symm)).toIso)
    (by
      intro d e f
      ext x
      exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)

/-- **Sheaves as local objects.** Let `S` present the `u`-small colimit diagrams of `X`, that is,
consist of the comparison maps `colim (y ∘ p) ⟶ y (p ∞)` for these diagrams `p`. A presheaf of large
spaces on `X` is `S`-local if and only if it carries `u`-small limits of `Xᵒᵖ` to limits. -/
theorem isLocal_iff_preservesSmallLimits {X : SSet.{u + 1}}
    {S : Set ((Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves X)}
    (hS : PresentsRelations (smallColimitDiagrams X) S) (F : (printedPresheaves X) _⦋0⦌) :
    IsLocal S F ↔ PreservesSmallLimits.{u} (presheafMap X F) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let G := presheafMap X F
  have hG : functionSpaceVertexEquiv _ _ G = F := Equiv.apply_symm_apply _ _
  constructor
  · intro hF K hK q hq
    have hKop : FunctorToTypes.Small.{u} K.op := small_op' hK
    let K₀ := FunctorToTypes.shrink.{u} K.op
    let e : (SSet.uliftFunctor.{u + 2, u + 1}).obj ((SSet.uliftFunctor.{u + 1, u}).obj K₀) ≅
        K.op := liftLiftShrinkIso K.op
    let e' : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        ((SSet.uliftFunctor.{u + 1, u}).obj K₀)).op ≅ K :=
      opFunctor.mapIso e ≪≫ opFunctorCompOpFunctorIso.app K
    have hq' := (isLimitDiagram_iff_of_iso e' q).1 hq
    obtain ⟨p, hp⟩ := exists_presheafCone_eq
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ e'.hom) ≫ q)
    have hpc : IsColimitDiagram p := (isColimitDiagram_iff_isLimitDiagram_opposite p).2
      ((isLimitDiagram_iff_postcomp_iso _ (liftedOpposite X).symm).2 (by rw [← hp] at hq'; exact hq'))
    let p₀ := IndAmbient.descendCone.{u + 1, u + 2} p
    have hp₀ : IndAmbient.liftCone.{u + 1, u + 2} p₀ = p := IndAmbient.liftCone_descendCone p
    have hmem : (⟨_, p⟩ : Σ K : SSet.{u + 2},
        (simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X)) ∈
          smallColimitDiagrams X :=
      ⟨K₀, p₀, (IndAmbient.isColimitDiagram_liftCone_iff p₀).1 (hp₀ ▸ hpc), by rw [hp₀]; rfl⟩
    obtain ⟨f, hf, c, hc, hm⟩ := hS.complete _ hmem
    have h₁ := (hm.sectionSpaceRestriction_iff hc F).2 (hF f hf)
    have h₂ := (isLimitDiagram_presheafCone_iff p G).2 (by rw [hG]; exact h₁)
    rw [hp, Category.assoc] at h₂
    exact (isLimitDiagram_iff_of_iso e' (q ≫ G)).2 h₂
  · intro hF f hf
    obtain ⟨x, hx, c, hc, hm⟩ := hS.sound f hf
    obtain ⟨K₀, p₀, hp₀, rfl⟩ := hx
    have hp : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} p₀) :=
      (IndAmbient.isColimitDiagram_liftCone_iff p₀).2 hp₀
    have h₁ := @hF _ (small_op' (small_liftLift K₀)) _ (isLimitDiagram_presheafCone hp)
    have h₂ := (isLimitDiagram_presheafCone_iff _ G).1 h₁
    rw [hG] at h₂
    exact (hm.sectionSpaceRestriction_iff hc F).1 h₂

/-- The full subcategory of sheaves of large spaces on `X` is reflective, for every quasicategory
`X`: the inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` has a left adjoint. -/
theorem exists_leftAdjoint_largeSheaves_ι (X : SSet.{u + 1}) :
    ∃ L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2}),
      IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨S, hSs, hS⟩ := exists_presentsRelations (smallColimitDiagrams X) (by
    rintro _ ⟨K₀, p, -, rfl⟩
    exact small_liftLift_succ K₀)
  have heq : largeSheaves.{u} X = fullSubcategory (printedPresheaves X)
      (fun x ↦ IsLocal S (HomotopyCategory.objEquiv x)) :=
    congrArg (fullSubcategory (printedPresheaves X))
      (funext fun _ ↦ propext (isLocal_iff_preservesSmallLimits hS _).symm)
  obtain ⟨L, hL⟩ :=
    (isPresentableQuasicategory_printedPresheaves X).isReflectiveSubcategory_isLocal.{u + 2, u + 1} S
  rw [heq]
  exact ⟨L, hL⟩

/-- **HTT Lemma 6.3.5.28 (1).** Let `X` be an ∞-topos. The inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` of
the sheaves of large spaces into the presheaves of large spaces admits a left exact left adjoint
`L`. Its composite with the Yoneda embedding is the embedding `X ⟶ Shv_{Ŝ}(X)`. -/
theorem exists_leftExact_leftAdjoint_largeSheaves_ι {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2}),
      IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι ∧ IsLeftExact L ∧
        AreHomotopic (printedYonedaEmbedding X ≫ L) (smallToLargeSheaves.{u} X) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨L, hL⟩ := exists_leftAdjoint_largeSheaves_ι X
  have hj : AreHomotopic (printedYonedaEmbedding X ≫ L) (smallToLargeSheaves.{u} X) := by
    have h : AreHomotopic ((smallToLargeSheaves.{u} X ≫ (largeSheaves.{u} X).ι) ≫ L)
        (smallToLargeSheaves.{u} X ≫ 𝟙 _) :=
      (areHomotopic_ι_comp_reflector hL).comp_left (smallToLargeSheaves.{u} X)
    rwa [smallToLargeSheaves_ι, Category.comp_id] at h
  refine ⟨L, hL, ?_, hj⟩
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  exact (isInfinityTopos_largeSheaves hX).isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp
    hX.admitsFiniteColimits_op (fun q hq ↦ hL.isColimitDiagram_comp q hq)
    (isLeftExact_of_areHomotopic_of_finiteLimits
      (admitsFiniteColimits_op_ulift hX.admitsFiniteColimits_op) hj.symm
      (isLeftExact_smallToLargeSheaves X hX.admitsFiniteColimits_op))

/-! ### Essentially small values -/

/-- The value of a presheaf of large spaces on `X` at an object of `X`. -/
abbrev presheafValue {X : SSet.{u + 1}} (F : (printedPresheaves X) _⦋0⦌)
    (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) : SSet.{u + 1} :=
  (spaces.vertexEquiv ((presheafMap X F).app (op ⦋0⦌) x)).obj

/-- A presheaf of large spaces has essentially small values if each of its values is an essentially
`u`-small space. -/
@[expose] def HasEssentiallySmallValues {X : SSet.{u + 1}} (F : (printedPresheaves X) _⦋0⦌) :
    Prop :=
  ∀ x, IsEssentiallySmallSpace.{u} (presheafValue F x)

private theorem presheafMap_app_eq {X : SSet.{u + 1}} (F : (printedPresheaves X) _⦋0⦌)
    (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) :
    (presheafMap X F).app (op ⦋0⦌) x = (evalAtVertex x spaces.{u + 1}).app (op ⦋0⦌) F := by
  conv_rhs => rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ _) F]
  exact (evalAtVertex_app_functionSpaceVertexEquiv _ x).symm

/-- Having essentially small values is invariant under equivalence of presheaves. -/
theorem HasEssentiallySmallValues.of_iso {X : SSet.{u + 1}} {F G : (printedPresheaves X) _⦋0⦌}
    (e : HomotopyCategory.mk F ≅ HomotopyCategory.mk G) (hF : HasEssentiallySmallValues F) :
    HasEssentiallySmallValues G := by
  intro x
  have e' := (mapHomotopyCategory (evalAtVertex x spaces.{u + 1})).mapIso e
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at e'
  have h := isEssentiallySmallSpace_vertexEquiv_of_iso e' (by rw [← presheafMap_app_eq]; exact hF x)
  unfold presheafValue
  rwa [presheafMap_app_eq]

/-- The representable presheaves on a locally small quasicategory have essentially small values. -/
theorem hasEssentiallySmallValues_printedYonedaEmbedding {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : ∀ x y : X _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌) :
    HasEssentiallySmallValues ((printedYonedaEmbedding X).app (op ⦋0⦌) V) := by
  obtain ⟨jEss, hjEss⟩ := printedYonedaEmbedding_factors_essSmallSpaces X hX
  intro x
  let G := (functionSpaceVertexEquiv _ _).symm (jEss.app (op ⦋0⦌) V)
  have hV : (printedYonedaEmbedding X).app (op ⦋0⦌) V =
      functionSpaceVertexEquiv _ _ (G ≫ essSmallSpaces.{u}.ι) := by
    rw [← hjEss, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rfl
  unfold presheafValue
  rw [hV, presheafMap, Equiv.symm_apply_apply]
  exact (mem_fullSubcategory_obj_zero _ _).1 (G.app (op ⦋0⦌) x).property

/-- A left adjoint `L` of the inclusion of the sheaves of large spaces factors, up to homotopy,
through the presheaves on the small ∞-category `C` of a left exact presentation `P(C) ⟶ X`: it is
the composite of the restriction along `C ⟶ P(C) ⟶ X` with the left adjoint `L̂` of
`largeSheavesPresentationRes`. Both functors preserve colimits and agree on representable
presheaves. -/
private theorem areHomotopic_sheafification_presentation {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {C : SSet.{u}} [C.Quasicategory] {L₀ : printedPresheaves C ⟶ X}
    {R₀ : X ⟶ printedPresheaves C} (adj : IsQuasicategoryLeftAdjoint L₀ R₀)
    (hR : SimplicialMap.IsFullyFaithful R₀)
    {LHat : printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C) ⟶
      (largeSheaves.{u} X : SSet.{u + 2})}
    (hadj : IsQuasicategoryLeftAdjoint LHat (largeSheavesPresentationRes.{u} adj))
    (hsq : AreHomotopic (presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C) ≫ LHat)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map L₀ ≫ smallToLargeSheaves.{u} X)) :
    AreHomotopic L
      (((pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (opFunctor.map L₀))).app spaces.{u + 1} ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1}) ≫ LHat) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (printedPresheaves (printedPresheaves C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let ρ := (pre (U.map (opFunctor.map L₀))).app spaces.{u + 1} ≫
    (pre (U.map (opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1}
  have hρ : (largeSheaves.{u} X).ι ≫ ρ = largeSheavesPresentationRes.{u} adj := by
    simp only [ρ, largeSheavesPresentationRes, presheafLargeSheavesRestriction, ← Category.assoc]
    rw [largeSheavesPrecomp_ι]
    intro K _ q hq
    exact adj.isColimitDiagram_comp q hq
  have hE := isInfinityTopos_largeSheaves hX
  refine (isFreeCocompletion_printedYonedaEmbedding X).areHomotopic_of_comp
    (fun K hK d ↦ by
      have : FunctorToTypes.Small.{u + 1} K := hK
      exact hE.admitsSmallColimits d) (fun K _ q hq ↦ hL.isColimitDiagram_comp q hq)
    (fun K hK q hq ↦ ?_) ?_
  · have h₁ := @preservesSmallColimits_pre_printedPresheaves _ _ L₀ K hK q hq
    have h₂ := @preservesSmallColimits_pre_printedPresheaves _ _
      (printedYonedaEmbedding C) K hK _ h₁
    have h₃ := hadj.isColimitDiagram_comp _ h₂
    simpa only [Category.assoc] using h₃
  · have hj : AreHomotopic (printedYonedaEmbedding X ≫ L) (smallToLargeSheaves.{u} X) := by
      have h : AreHomotopic ((smallToLargeSheaves.{u} X ≫ (largeSheaves.{u} X).ι) ≫ L)
          (smallToLargeSheaves.{u} X ≫ 𝟙 _) :=
        (areHomotopic_ι_comp_reflector hL).comp_left (smallToLargeSheaves.{u} X)
      rwa [smallToLargeSheaves_ι, Category.comp_id] at h
    refine hj.trans ?_
    have h₁ : printedYonedaEmbedding X ≫ ρ ≫ LHat =
        (smallToLargeSheaves.{u} X ≫ largeSheavesPresentationRes.{u} adj) ≫ LHat := by
      rw [← hρ, ← smallToLargeSheaves_ι]
      simp only [Category.assoc]
    rw [h₁]
    have h₂ := (areHomotopic_smallToLargeSheaves_presentationRes adj).comp_right LHat
    have h₃ := hsq.comp_left (U.map R₀)
    have h₄' : AreHomotopic (U.map (R₀ ≫ L₀)) (U.map (𝟙 X)) :=
      (adj.areHomotopic_counit hR).uliftFunctor_map
    have h₄ := h₄'.comp_right (smallToLargeSheaves.{u} X)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] at h₄
    rw [Category.assoc] at h₂
    exact (h₂.trans (h₃.trans h₄)).symm

/-- **HTT Lemma 6.3.5.28 (2).** Let `X` be an ∞-topos and let `L` be a left adjoint of the
inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`. If each of the spaces `F(x)` is essentially small, then each
of the spaces `LF(x)` is essentially small.

As in Remark 6.3.5.17, `LF` is computed from the restriction of `F` to the small ∞-category of a
left exact presentation of `X`, which is a presheaf of small spaces; such presheaves are carried to
representable sheaves. -/
theorem hasEssentiallySmallValues_sheafification {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F : (printedPresheaves X) _⦋0⦌} (hF : HasEssentiallySmallValues F) :
    HasEssentiallySmallValues ((L ≫ (largeSheaves.{u} X).ι).app (op ⦋0⦌) F) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨C, _, L₀, R₀, adj, hR, hL₀⟩ := exists_printedPresentation hX
  obtain ⟨LHat, hadj, -, hsq⟩ :=
    exists_leftAdjoint_largeSheavesPresentationRes hX.admitsSmallColimits adj hL₀
  let D := (SSet.uliftFunctor.{u + 1, u}).obj C
  have : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLρ := areHomotopic_sheafification_presentation hX hL adj hR hadj hsq
  -- The restriction of `F` to `C`.
  let G : U.obj D.op ⟶ spaces.{u + 1} :=
    U.map (opFunctor.map (printedYonedaEmbedding C)) ≫ U.map (opFunctor.map L₀) ≫ presheafMap X F
  have hρF : (((pre (U.map (opFunctor.map L₀))).app spaces.{u + 1} ≫
      (pre (U.map (opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1}).app (op ⦋0⦌)
        F) = functionSpaceVertexEquiv _ _ G := by
    conv_lhs => rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ _) F]
    simp only [NatTrans.comp_app, types_comp_apply, G]
    rfl
  obtain ⟨F₀, hF₀⟩ := exists_smallSpaceFactorization_of_essentiallySmall (A := D.op) G
    (fun a ↦ hF _)
  let w : (U.obj ((ihom D.op).obj spaces.{u})) _⦋0⦌ := ULift.up (functionSpaceVertexEquiv _ _ F₀)
  have hw : (presheavesValueLift D).app (op ⦋0⦌) w =
      functionSpaceVertexEquiv _ _ (U.map F₀ ≫ spacesValueUniverseLift.{u}) := by
    simp only [presheavesValueLift, NatTrans.comp_app, types_comp_apply, w,
      simplicialULiftExpComparison_vertex, functionSpaceVertexEquiv_post]
    rfl
  -- Step 1: the representable sheaf `j(L₀ F₀)` has small values.
  have h₁ : HasEssentiallySmallValues ((U.map L₀ ≫ printedYonedaEmbedding X).app (op ⦋0⦌) w) :=
    hasEssentiallySmallValues_printedYonedaEmbedding
      (InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{u, u + 1} hX)
      ((U.map L₀).app (op ⦋0⦌) w)
  -- Step 2: it is `L̂` applied to the small presheaf `F₀`.
  have hsq' : AreHomotopic (presheavesValueLift D ≫ LHat ≫ (largeSheaves.{u} X).ι)
      (U.map L₀ ≫ printedYonedaEmbedding X) := by
    have h := hsq.comp_right (largeSheaves.{u} X).ι
    rwa [Category.assoc, Category.assoc, smallToLargeSheaves_ι] at h
  obtain ⟨e₂⟩ := hsq'.nonempty_vertex_iso w
  have h₂ := HasEssentiallySmallValues.of_iso e₂.symm h₁
  -- Step 3: `F₀` is equivalent to the restriction of `F`.
  obtain ⟨e₃⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hF₀
  rw [← hw, ← hρF] at e₃
  have e₃' := (mapHomotopyCategory (LHat ≫ (largeSheaves.{u} X).ι)).mapIso e₃
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at e₃'
  have h₃ := HasEssentiallySmallValues.of_iso e₃' (by simpa only [NatTrans.comp_app,
    types_comp_apply] using h₂)
  -- Step 4: `LF` is `L̂` applied to the restriction of `F`.
  obtain ⟨e₄⟩ := (hLρ.comp_right (largeSheaves.{u} X).ι).nonempty_vertex_iso F
  refine HasEssentiallySmallValues.of_iso e₄.symm ?_
  simpa only [NatTrans.comp_app, types_comp_apply, Category.assoc] using h₃

end

end HigherToposTheory.LargeUniverseToposSheaves
