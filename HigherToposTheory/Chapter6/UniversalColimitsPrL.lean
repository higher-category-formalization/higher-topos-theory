module

public import HigherToposTheory.Chapter6.UniversalColimitsClassifier
public import HigherToposTheory.Chapter7.SheafLimitEquivalence
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.SmallLimitReduction
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections

/-!
# Condition (3) of HTT Theorem 6.1.3.9 with limits taken in `Pr^L`

[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566), April 9, 2017
(printed p. 548), condition (3): the codomain fibration `Fun(Δ¹, X) ⟶ X` of a presentable
∞-category `X` is classified by a functor `Xᵒᵖ ⟶ Pr^L` that preserves limits. The limits are those
of `Pr^L`. `SmallColimitDescent.universalColimits_tfae` proves the theorem with these limits taken
in the ∞-category `Cat_∞` of large ∞-categories.

[HTT Proposition 5.5.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=488) (printed
p. 470) states that `Pr^L` admits small limits and that its inclusion in `Cat_∞` preserves them.
This module assumes that statement, as the two hypotheses
`AdmitsSmallLimitsOfSize.{u} prL.{u}` and `PreservesSmallLimitsOfSize.{u} prL.{u}.ι`, and proves
that the two readings of condition (3) agree. The source uses this comparison implicitly.

The comparison holds for any map `ι : S ⟶ T` of quasicategories that reflects equivalences, when
`S` has small limits and `ι` preserves them: then `ι` also reflects small limits. For a limit cone
`q₀` in `S` and a cone `q` over the same diagram, the canonical map from the apex of `q` to the
apex of `q₀` is an equivalence in `S` exactly when its image is one in `T` (HTT Remark 7.3.3.2
gives the comparison criterion). The inclusion `Pr^L ⊆ Cat_∞` reflects equivalences: the inverse
of a colimit-preserving equivalence preserves colimits.

## Main declarations

* `isLimitDiagram_iff_isLimitDiagram_comp_of_reflectsEquivalences`: the comparison for a map of
  quasicategories that reflects equivalences.
* `isEquivalenceEdge_of_comp_prL_ι`: the inclusion `Pr^L ⊆ Cat_∞` reflects equivalences.
* `isLimitDiagram_prL_iff`, `isColimitDiagram_largePrLOp_iff`: given HTT 5.5.3.13, a small cone in
  `Pr^L` is a limit cone if and only if it is one in `Cat_∞`, and dually for `(Pr^L)ᵒᵖ`.
* `SmallColimitDescent.universalColimits_tfae_of_prLLimits`: given HTT 5.5.3.13, the four
  conditions of HTT Theorem 6.1.3.9 as printed are equivalent.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section CreatesLimits

variable {K S T : SSet.{v}}

private theorem yonedaEquiv_symm_app {A B : SSet.{v}} {n : SimplexCategory} (f : A ⟶ B)
    (x : A.obj (op n)) :
    SSet.yonedaEquiv.symm (f.app (op n) x) = SSet.yonedaEquiv.symm x ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem change_coneVertex (ι : S ⟶ T) {p : K ⟶ S} (c : simplicialLeftCone K ⟶ S)
    (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategoryChange p (𝟙 K) ι (by rw [Category.id_comp])).app (op ⦋0⦌)
        (coneVertex c hc) =
      coneVertex (c ≫ ι) (by rw [← Category.assoc, hc]) := by
  apply (simplicialOvercategoryVertexEquiv (p ≫ ι)).injective
  apply Subtype.ext
  have hR : ((simplicialOvercategoryVertexEquiv (p ≫ ι))
      (coneVertex (c ≫ ι) (by rw [← Category.assoc, hc]))).val = c ≫ ι := by
    unfold coneVertex
    rw [Equiv.apply_symm_apply]
  rw [hR, simplicialOvercategoryVertexEquiv_apply_val, yonedaEquiv_symm_app,
    simplicialOvercategoryHomEquiv_change, ← simplicialOvercategoryVertexEquiv_apply_val]
  unfold coneVertex
  rw [Equiv.apply_symm_apply]
  change simplicialJoinBifunctor.map (𝟙 ((Δ[0] : SSet.{v}), K)) ≫ c ≫ ι = c ≫ ι
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem isEquivalenceEdge_comp {A B : SSet.{v}} [B.Quasicategory] {e : (Δ[1] : SSet.{v}) ⟶ A}
    (he : IsEquivalenceEdge e) (F : A ⟶ B) : IsEquivalenceEdge (e ≫ F) := by
  let edge := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hmap : (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ F))).edge = (edge.map F).edge :=
    SSet.yonedaEquiv_comp e F
  have : IsIso (SSet.HomotopyCategory.homMk edge) := he
  exact isIso_homMk_of_edge_eq _ _ hmap.symm
    ((SSet.mapHomotopyCategory F).map_isIso (SSet.HomotopyCategory.homMk edge))

/-- Let `ι : S ⟶ T` be a map of quasicategories that reflects equivalences, and let `q₀` be a cone
in `S` that is a limit cone in `S` and whose image under `ι` is a limit cone in `T`. Then a cone `q`
in `S` over the same diagram is a limit cone in `S` if and only if `q ≫ ι` is a limit cone in
`T`. -/
theorem isLimitDiagram_iff_isLimitDiagram_comp_of_reflectsEquivalences [S.Quasicategory]
    [T.Quasicategory] (ι : S ⟶ T)
    (hRefl : ∀ e : (Δ[1] : SSet.{v}) ⟶ S, IsEquivalenceEdge (e ≫ ι) → IsEquivalenceEdge e)
    {q₀ q : simplicialLeftCone K ⟶ S}
    (h : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ q₀)
    (hq₀ : IsLimitDiagram q₀) (hq₀ι : IsLimitDiagram (q₀ ≫ ι)) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ ι) := by
  let p : K ⟶ S := simplicialLeftConeDiagram.app K ≫ q
  obtain ⟨e⟩ := exists_coneComparisonEdge (p := p) q q₀ rfl h.symm hq₀
  let Φ := simplicialOvercategoryChange p (𝟙 K) ι (by rw [Category.id_comp])
  let e' := (e.map Φ).ofEq (change_coneVertex ι q rfl) (change_coneVertex ι q₀ h.symm)
  refine (isLimitDiagram_iff_isEquivalenceEdge_coneComparison hq₀ e).trans
    (Iff.trans ?_ (isLimitDiagram_iff_isEquivalenceEdge_coneComparison hq₀ι e').symm)
  have hEdge : SSet.yonedaEquiv.symm (coneComparisonApexEdge e').edge =
      SSet.yonedaEquiv.symm (coneComparisonApexEdge e).edge ≫ ι := by
    rw [← yonedaEquiv_symm_app]
    congr 1
    change (Φ ≫ simplicialOvercategoryProjection (p ≫ ι)).app _ e.edge =
      (simplicialOvercategoryProjection p ≫ ι).app _ e.edge
    rw [simplicialOvercategoryChange_projection]
  have hIff := congrArg IsEquivalenceEdge hEdge
  exact ⟨fun h' ↦ hIff.mpr (isEquivalenceEdge_comp h' ι), fun h' ↦ hRefl _ (hIff.mp h')⟩

end CreatesLimits

section Conservative

variable {C : SSet.{v}} [C.Quasicategory] {S : C.Subcomplex} [(S : SSet.{v}).Quasicategory]

/-- Let `S` be a subcomplex of a quasicategory `C` that contains every equivalence of `C` between
vertices of `S`, and that contains a `2`-simplex of `C` whenever it contains its faces `d₂` and
`d₀`. Then an edge of `S` is an equivalence in `S` if it is an equivalence in `C`. -/
theorem isEquivalenceEdge_of_comp_subcomplex_ι
    (hRep : ∀ g : C _⦋1⦌, C.δ 1 g ∈ S.obj (op ⦋0⦌) → C.δ 0 g ∈ S.obj (op ⦋0⦌) →
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' g)) → g ∈ S.obj (op ⦋1⦌))
    (hTwo : ∀ σ : C _⦋2⦌, C.δ 2 σ ∈ S.obj (op ⦋1⦌) → C.δ 0 σ ∈ S.obj (op ⦋1⦌) →
      σ ∈ S.obj (op ⦋2⦌))
    (e : (Δ[1] : SSet.{v}) ⟶ S) (he : IsEquivalenceEdge (e ≫ S.ι)) : IsEquivalenceEdge e := by
  let E := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hIso : IsIso (SSet.HomotopyCategory.homMk (E.map S.ι)) :=
    isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ S.ι))) _
      (SSet.yonedaEquiv_comp e S.ι) he
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIso
  have hInvIso : IsIso (SSet.HomotopyCategory.homMk I.inv) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.invStructInv⟩
  have hInv : I.inv.edge ∈ S.obj (op ⦋1⦌) := by
    refine hRep _ ?_ ?_ (isIso_homMk_of_edge_eq I.inv (SSet.Edge.mk' I.inv.edge) rfl hInvIso)
    · rw [I.inv.src_eq]; exact ((S : SSet.{v}).δ 0 (SSet.yonedaEquiv e)).2
    · rw [I.inv.tgt_eq]; exact ((S : SSet.{v}).δ 1 (SSet.yonedaEquiv e)).2
  have hE : (E.map S.ι).edge ∈ S.obj (op ⦋1⦌) := (SSet.yonedaEquiv e).2
  have h₁ : I.homInvId.simplex ∈ S.obj (op ⦋2⦌) :=
    hTwo _ (by rw [I.homInvId.d₂]; exact hE) (by rw [I.homInvId.d₀]; exact hInv)
  have h₂ : I.invHomId.simplex ∈ S.obj (op ⦋2⦌) :=
    hTwo _ (by rw [I.invHomId.d₂]; exact hInv) (by rw [I.invHomId.d₀]; exact hE)
  let inv : SSet.Edge ((S : SSet.{v}).δ 0 (SSet.yonedaEquiv e)) ((S : SSet.{v}).δ 1 (SSet.yonedaEquiv e)) :=
    (I.inv.toSubcomplex S hInv).ofEq rfl rfl
  have J : SSet.Edge.InvStruct E :=
    { inv := inv
      homInvId := (I.homInvId.toSubcomplex S h₁).ofEq rfl rfl rfl
      invHomId := (I.invHomId.toSubcomplex S h₂).ofEq rfl rfl rfl }
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨J⟩

end Conservative

section PrL

private theorem yonedaEquiv_δ_comp {X : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{v}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ f) = X.δ i (SSet.yonedaEquiv f) := by
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ i) ≫ f) = _
  rw [← SSet.yonedaEquiv_naturality]
  rfl

/-- The inclusion `Pr^L ⊆ Cat_∞` of large ∞-categories reflects equivalences. -/
theorem isEquivalenceEdge_of_comp_prL_ι (e : (Δ[1] : SSet.{u + 2}) ⟶ prL.{u})
    (he : IsEquivalenceEdge (e ≫ prL.{u}.ι)) : IsEquivalenceEdge e := by
  refine isEquivalenceEdge_of_comp_subcomplex_ι (fun g h₁ _ hg ↦ ?_) (fun σ h₂ h₀ ↦ ?_) e he
  · have hSrc : IsPresentableQuasicategory.{u, u + 1}
        (catInfinityEdgeSource (SSet.yonedaEquiv.symm g)).1 := by
      change IsPresentableQuasicategory.{u, u + 1}
        (catInfinity.vertexEquiv (SSet.yonedaEquiv (edgeEndpointPoint _ 0))).1
      rw [edgeEndpointPoint_zero, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (mem_prL_obj_zero_iff _).1 h₁
    have h := mem_prL_of_isIso_source (SSet.yonedaEquiv.symm g)
      (by rwa [Equiv.apply_symm_apply]) hSrc
    rwa [Equiv.apply_symm_apply] at h
  · have h := mem_prLAt_of_twoSimplex.{u, u + 1} (SSet.yonedaEquiv.symm σ)
      (by rwa [yonedaEquiv_δ_comp, Equiv.apply_symm_apply])
      (by rwa [yonedaEquiv_δ_comp, Equiv.apply_symm_apply])
    rwa [Equiv.apply_symm_apply] at h

private theorem small_op (K : SSet.{v}) [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := fun d ↦ by
  have : Small.{u} (K.obj d) := hK d
  exact small_of_injective SSet.opObjEquiv.injective

private theorem isColimitDiagram_comp_iso_iff {K X Y : SSet.{v}} (e : X ≅ Y)
    (q : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ X) :
    IsColimitDiagram (q ≫ e.hom) ↔ IsColimitDiagram q := by
  refine (isColimitDiagram_iff_isLimitDiagram_opposite _).trans
    (Iff.trans ?_ (isColimitDiagram_iff_isLimitDiagram_opposite q).symm)
  rw [oppositeCoconeDiagram_postcomp]
  exact isLimitDiagram_comp_iso_iff (SSet.opFunctor.mapIso e) (oppositeCoconeDiagram q)

variable (hAdm : AdmitsSmallLimitsOfSize.{u, u + 2} (prL.{u} : SSet.{u + 2}))
  (hPres : PreservesSmallLimitsOfSize.{u, u + 2} prL.{u}.ι)
include hAdm hPres

/-- If `Pr^L` admits small limits and its inclusion in `Cat_∞` preserves them (HTT Proposition
5.5.3.13), then a small cone in `Pr^L` is a limit cone if and only if it is a limit cone in
`Cat_∞`. -/
theorem isLimitDiagram_prL_iff {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ prL.{u}) :
    IsLimitDiagram q ↔ IsLimitDiagram (q ≫ prL.{u}.ι) := by
  obtain ⟨q₀, hq₀, hlim⟩ := hAdm (K := K) (simplicialLeftConeDiagram.app K ≫ q : K ⟶ prL.{u})
  exact isLimitDiagram_iff_isLimitDiagram_comp_of_reflectsEquivalences prL.{u}.ι
    isEquivalenceEdge_of_comp_prL_ι hq₀.symm hlim (hPres q₀ hlim)

/-- If `Pr^L` admits small limits and its inclusion in `Cat_∞` preserves them (HTT Proposition
5.5.3.13), then a small cocone in `(Pr^L)ᵒᵖ` is a colimit cocone if and only if it is a colimit
cocone in `Cat_∞ᵒᵖ`. -/
theorem isColimitDiagram_largePrLOp_iff {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (q : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ largePrLOp.{u}) :
    IsColimitDiagram q ↔ IsColimitDiagram (q ≫ largePrLOp.{u}.ι) := by
  have : FunctorToTypes.Small.{u} K.op := small_op K
  let q' := q ≫ prLOpIso.{u}.inv
  let εA := opFunctorCompOpFunctorIso.app (prL.{u} : SSet.{u + 2})
  let εB := opFunctorCompOpFunctorIso.app largeCatInfinity.{u}
  let εC := (SSet.opFunctor.mapIso catInfinity.oppositeIso.{u + 1}).symm ≪≫ εB
  have hq : q' ≫ prLOpIso.{u}.hom = q := by simp [q']
  have hqι : q ≫ largePrLOp.{u}.ι =
      q' ≫ SSet.opFunctor.map prL.{u}.ι ≫ catInfinity.oppositeIso.{u + 1}.hom := by
    rw [← hq, Category.assoc, prLOpIso_hom_ι]
  have hNat : SSet.opFunctor.map (SSet.opFunctor.map prL.{u}.ι) ≫ εB.hom = εA.hom ≫ prL.{u}.ι :=
    opFunctorCompOpFunctorIso.hom.naturality prL.{u}.ι
  have hEq : oppositeCoconeDiagram (q ≫ largePrLOp.{u}.ι) ≫ εC.hom =
      (oppositeCoconeDiagram q' ≫ εA.hom) ≫ prL.{u}.ι := by
    rw [hqι, oppositeCoconeDiagram_postcomp]
    simp only [εC, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.map_comp,
      Category.assoc]
    rw [← Functor.map_comp_assoc SSet.opFunctor catInfinity.oppositeIso.{u + 1}.hom,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, hNat]
  have h₁ : IsColimitDiagram q ↔ IsLimitDiagram (oppositeCoconeDiagram q' ≫ εA.hom) := by
    rw [← hq]
    exact (isColimitDiagram_comp_iso_iff _ q').trans
      ((isColimitDiagram_iff_isLimitDiagram_opposite q').trans
        (isLimitDiagram_comp_iso_iff εA _).symm)
  have h₂ : IsColimitDiagram (q ≫ largePrLOp.{u}.ι) ↔
      IsLimitDiagram ((oppositeCoconeDiagram q' ≫ εA.hom) ≫ prL.{u}.ι) := by
    rw [← hEq]
    exact (isColimitDiagram_iff_isLimitDiagram_opposite _).trans
      (isLimitDiagram_comp_iso_iff εC _).symm
  exact h₁.trans ((@isLimitDiagram_prL_iff.{u} hAdm hPres K.op this
    (oppositeCoconeDiagram q' ≫ εA.hom)).trans h₂.symm)

/-- If `Pr^L` admits small limits and its inclusion in `Cat_∞` preserves them (HTT Proposition
5.5.3.13), then a functor into `(Pr^L)ᵒᵖ` preserves small colimits if and only if its composite
with the inclusion in `Cat_∞ᵒᵖ` does. -/
theorem preservesSmallColimits_largePrLOp_iff {T : SSet.{u + 2}} (χ : T ⟶ largePrLOp.{u}) :
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ ↔
      PresheafAmbient.PreservesSmallColimits.{u, u + 2} (χ ≫ largePrLOp.{u}.ι) := by
  constructor
  · intro h K _ q hq
    exact (isColimitDiagram_largePrLOp_iff hAdm hPres (K := K) (q ≫ χ)).1 (h q hq)
  · intro h K _ q hq
    exact (isColimitDiagram_largePrLOp_iff hAdm hPres (K := K) (q ≫ χ)).2 (h q hq)

end PrL

namespace SmallColimitDescent

/-- **HTT Theorem 6.1.3.9, with condition (3) as printed, given HTT Proposition 5.5.3.13.** Let `X`
be a presentable ∞-category, and suppose that `Pr^L` admits small limits and that its inclusion in
the ∞-category `Cat_∞` of large ∞-categories preserves them (the statement of HTT Proposition
5.5.3.13). The following are equivalent.
1. Small colimits in `X` are universal, and Cartesian transformations are stable under pushouts in
   `Fun(Δ¹, X)`.
2. Small colimits in `X` are universal, and the class of all morphisms of `X` is local.
3. The Cartesian fibration `target : Fun(Δ¹, X) ⟶ X` is classified by a functor `Xᵒᵖ ⟶ Pr^L` that
   preserves small limits, the limits being taken in `Pr^L`. The statement uses the opposite
   functor `χ : X ⟶ (Pr^L)ᵒᵖ`, which preserves small colimits.
4. Descent: for every transformation `α : p ⟶ q` of cones `K^▷ ⟶ X` over a small `K`, with `q` a
   colimit cone and `α|K` Cartesian, `p` is a colimit cone if and only if `α` is Cartesian. -/
theorem universalColimits_tfae_of_prLLimits {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hAdm : AdmitsSmallLimitsOfSize.{u, u + 2} (prL.{u} : SSet.{u + 2}))
    (hPres : PreservesSmallLimitsOfSize.{u, u + 2} prL.{u}.ι) :
    List.TFAE
      [HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X,
        HasSmallUniversalColimits.{u + 1, u} X ∧
          LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
            (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)),
        ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ largePrLOp.{u},
          ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u}.ι) ∧
            PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ,
        ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
          (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
          IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
          (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)] := by
  have h := universalColimits_tfae hX
  have h3 : (∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1},
        ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, u + 1} χ ∧
          PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ) ↔
      ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ largePrLOp.{u},
        ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u}.ι) ∧
          PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ := by
    constructor
    · rintro ⟨_, hχ, ⟨χ', rfl⟩, hP⟩
      exact ⟨χ', hχ, (preservesSmallColimits_largePrLOp_iff hAdm hPres χ').2 hP⟩
    · rintro ⟨χ', hχ, hP⟩
      exact ⟨χ' ≫ largePrLOp.{u}.ι, hχ, ⟨χ', rfl⟩,
        (preservesSmallColimits_largePrLOp_iff hAdm hPres χ').1 hP⟩
  have h12 := h.out 1 2
  have h13 := h.out 1 3
  have h14 := h.out 1 4
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13.trans h3
  tfae_have 1 ↔ 4 := h14
  tfae_finish

end SmallColimitDescent

end

end HigherToposTheory
