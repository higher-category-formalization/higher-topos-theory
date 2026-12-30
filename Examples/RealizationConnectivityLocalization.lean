module

public import Examples.ConnectivityLocalization
public import HigherToposTheory.Chapter6.RealizationStrictCocones
import all HigherToposTheory.Chapter6.RealizationStrictCocones
import all Examples.ConnectivityLocalization
import all HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# A moving augmented transformation in the ∞-topos of spaces

The zeroth row is the identity of a point. All positive rows and the
augmentation are the transposition of the walking isomorphism. We use a
coherent cylinder of arrows, not a list of unrelated component edges.
We compare the unaugmented diagram with the constant strict identity on a
point. Thus the strict apex is *not* the given transposition. We transfer
this comparison through the actual presheaf replacement in every degree.
-/

public section

noncomputable section

open CategoryTheory Limits SSet Opposite MonoidalClosed MonoidalCategory
open LeanFormalizations.Quasicategories (kanComplex_standardPoint
  exists_coherentIso_of_isomorphic_vertices isKappaSmall_aleph0_iff)
open HigherToposTheory.BisimplicialDiagonal HigherToposTheory.RealizationConnectivity
open HigherToposTheory.RealizationLocalization
open CartesianMonoidalCategory (snd whiskerRight_snd)
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] coherentIso_kanComplex kanComplex_standardPoint realizationRowsKan

private abbrev P := PresheafAmbient.presheaves.{u,0} (Δ[0] : SSet.{u})

private def down : P.{u} ≅ printedPresheaves (Δ[0] : SSet.{u}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift) (by intros; rfl)

private abbrev presentation : P.{u} ≅ spaces.{u} := down ≪≫ presheaves.pointIso

private theorem lex_iso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (limits : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c) :
    IsLeftExact e.hom := by
  let := quasicategory_op (X := C)
  let := quasicategory_op (X := D)
  have hc := admitsFiniteColimits_op_iff_exists_isInfinityLimit (X := C) |>.2 limits
  have hClosed : IsKappaClosed C.op Cardinal.aleph0.{u} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
    intro K hK p
    let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
    exact (admitsFiniteColimits_iff_exists_isInfinityColimit _).1 hc K p
  apply (isKappaLeftExact_iff_op _ _).2
  apply (isRightExact_iff_preservesFiniteColimits hClosed _).2
  intro K _ q hq
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) q).2 hq

private theorem presentation_lex : IsLeftExact presentation.{u}.hom :=
  lex_iso presentation (fun _ ↦ PresheafAmbient.finiteLimits Δ[0])

set_option backward.isDefEq.respectTransparency false in
/-- A witness for the full topos hypothesis, including the smallness
condition on filtered colimits and the ambient lift. -/
theorem spaces_topos : IsInfinityTopos.{u,0} spaces.{u} := by
  let e := presentation.{u}
  refine ⟨Δ[0], inferInstance, e.hom, e.inv, adjoint_iso e,
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1, presentation_lex, Cardinal.aleph0, ?_⟩
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      let : (functorSimplicialSet ((SSet.uliftFunctor.{u+1,u}).obj (Δ[0] : SSet.{u}).op) spaces.{u}).Quasicategory :=
        inferInstanceAs (presheaves (Δ[0] : SSet.{u})).Quasicategory
      obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_functorSpaces (d ≫ down.hom)
      refine ⟨q ≫ down.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) q).2 hcol⟩
      rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      rwa [Category.comp_id]

private theorem index_contractible : IsWeaklyContractible (simplexCategoryNerve.{u}).op := by
  have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun y ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y.unop))).op)
      (fun y f ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact (isWeaklyContractible_iff_of_iso (nerveOpIso (AsSmall.{u} SimplexCategory))).1
    (isWeaklyContractible_nerve_of_isInitial hInit)

private def label (v : augmentedSimplicialObjectIndex.{u} _⦋0⦌) : WalkingIso :=
  match AsSmall.down.obj (v.obj 0).unop with
  | WithInitial.star => WalkingIso.one
  | WithInitial.of d => if d.len = 0 then WalkingIso.zero else WalkingIso.one

private def labels : augmentedSimplicialObjectIndex.{u} ⟶ coherentIso :=
  (coherentIso.homEquivVertices _).symm label

private theorem labels_app (v : augmentedSimplicialObjectIndex.{u} _⦋0⦌)
    (x : coherentIso.{u} _⦋0⦌) (hx : label v = x.obj 0) : labels.app _ v = x := by
  apply ComposableArrows.ext₀
  change coherentIso.homEquivVertices _ labels v = x.obj 0
  rw [labels, Equiv.apply_symm_apply, hx]

private theorem labels_component
    {H : coherentIso.{u+1} ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}}
    {x : coherentIso.{u+1} _⦋0⦌} {f : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u}}
    (h : H.app _ x = functionSpaceVertexEquiv _ _ f)
    (v : augmentedSimplicialObjectIndex.{u+1} _⦋0⦌) (hx : label v = x.obj 0) :
    (functionSpaceVertexEquiv _ _).symm ((labels ≫ H).app _ v) = f := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, labels_app v x hx, h,
    Equiv.symm_apply_apply]

private theorem labels_realize
    (H : coherentIso.{u+1} ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :
    Realizes (labels ≫ H) := by
  intro i
  refine ⟨rfl, ?_⟩
  rw [augmentedSimplicialObjectConeEquiv_apply]
  apply (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
    index_contractible _ ?_).2
  all_goals
    intro e
    exact isIso_homMk_map (H ≫ LeanFormalizations.Quasicategories.arrowEndpoint _ i)
      (isIso_homMk_of_kanComplex _)

private abbrev unitEdge :=
  SSet.yonedaEquiv.symm (spacesEdge (𝟙 (Δ[0] : SSet.{u}))).edge

private abbrev swapEdge := SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge

private theorem unit_ne_swap : unitEdge.{u} ≠ swapEdge.{u} := by
  intro h
  have he := congrArg SSet.yonedaEquiv h
  rw [unitEdge, swapEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  have hs := congrArg (spaces.{u}.δ 1) he
  rw [Edge.src_eq, Edge.src_eq] at hs
  have hX : (Δ[0] : SSet.{u}) = coherentIso :=
    congrArg (fun x ↦ (spaces.vertexEquiv x).obj) hs
  have hi : Subsingleton (coherentIso.{u} _⦋0⦌) := by
    rw [← hX]
    exact ⟨fun x y ↦ stdSimplex.obj₀Equiv.injective (by apply Fin.ext; omega)⟩
  exact swap_moves coherentIso.x₀ (Subsingleton.elim _ _)

open CartesianMonoidalCategory in
private theorem contract_labels {K : SSet.{u}} (p : K ⟶ coherentIso) :
    AreHomotopic p (SSet.const coherentIso.x₀) := by
  let i := coprod.desc (lift (𝟙 K) (SSet.const coherentIso.x₀))
    (lift (𝟙 K) (SSet.const coherentIso.x₁))
  let f : K ⨿ K ⟶ coherentIso := coprod.desc p (SSet.const coherentIso.x₀)
  have sq : CommSq f i (terminal.from coherentIso) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have := coherentIso.rlp_terminal_from i
    (mono_coprod_desc_const_endpoints K _ coherentIso_x₀_ne_x₁)
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
    coherentIso_x₀_ne_x₁ _ _).2 ⟨sq.lift, ?_, ?_⟩
  · simpa only [i, f, coprod.inl_desc_assoc, coprod.inl_desc] using
      congrArg (coprod.inl ≫ ·) sq.fac_left
  · simpa only [i, f, coprod.inr_desc_assoc, coprod.inr_desc] using
      congrArg (coprod.inr ≫ ·) sq.fac_left

set_option backward.isDefEq.respectTransparency false in
private theorem strict_point {b : SimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})}
    (h : AreHomotopic b (SSet.const (functionSpaceVertexEquiv _ _ unitEdge))) (n : ℕ) :
    HasStrictCocones n b := by
  let K := (simplexCategoryNerve.{u+1}).op
  let x := spaces.ofKan (KanCat.of (Δ[0] : SSet.{u}))
  let c : simplicialRightCone K ⟶ spaces.{u} := SSet.const x
  have hc : IsColimitDiagram c := by
    have r := isSimplicialResolution_const x
    rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const] at r
    exact r
  let T : simplicialRightCone K ⊗ Δ[1] ⟶ spaces.{u} := snd _ _ ≫ unitEdge
  let F := (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})
  have wa : simplicialGeometricWeakEquivalences
      (BisimplicialDiagonal.augmentation F ≫ colimit.desc F ⟨Δ[0], 𝟙 F⟩) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (BisimplicialDiagonal.augmentation F ≫ colimit.desc F ⟨Δ[0], 𝟙 F⟩) (𝟙 (Δ[0] : SSet.{u}))]
    exact simplicialGeometricWeakEquivalences.id_mem _
  refine ⟨_, c, c, T, 𝟙 (Δ[0] : SSet.{u}), F, F, 𝟙 F, 𝟙 F, 𝟙 F, h, hc, hc,
    ?_, ?_, ?_, ?_, fun _ _ ↦ simplicialGeometricWeakEquivalences.id_mem _, fun _ ↦ rfl, wa, wa⟩
  · dsimp only [T, unitEdge]
    rw [← Category.assoc, SSet.ι₀_snd,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)),
      ← stdSimplex.δ_one_eq_const, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.src_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · dsimp only [T, unitEdge]
    rw [← Category.assoc, SSet.ι₁_snd,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)),
      ← stdSimplex.δ_zero_eq_const, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · let d : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u} :=
      SSet.const (functionSpaceVertexEquiv _ _ unitEdge)
    have hd := prism_component (𝟙 _) d
    have he := prism_restrict (stdSimplex.isTerminalObj₀.from K) d
    dsimp only [d] at hd he
    rw [id_whiskerRight, Category.id_comp, component, Category.id_comp,
      SSet.yonedaEquiv_const, Equiv.symm_apply_apply] at hd
    rw [hd, ← Category.assoc, whiskerRight_snd, SSet.comp_const] at he
    dsimp only [T]
    rw [← Category.assoc, whiskerRight_snd]
    exact he
  · dsimp only [T]
    rw [← Category.assoc, whiskerRight_snd]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem moving_diagram :
    ∃ a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}),
      Realizes a ∧ term a 0 = unitEdge ∧ (∀ k, term a (k+1) = swapEdge) ∧
      augmentation a = swapEdge ∧ ∀ n, HasStrictCocones n a.forget := by
  let p := stdSimplex.isTerminalObj₀.from coherentIso.{u}
  have h : AreHomotopic unitEdge.{u} swapEdge :=
    (areHomotopic_spacesEdge_of_square swap (𝟙 _) p p (stdSimplex.isTerminalObj₀.hom_ext _ _)
      coherentIso_isWeaklyContractible coherentIso_isWeaklyContractible).symm
  obtain ⟨iso⟩ : Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ unitEdge.{u}) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ swapEdge.{u})) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨H, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices iso
  refine ⟨labels ≫ H, labels_realize H, ?_, ?_, ?_, ?_⟩
  · rw [term, AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    exact labels_component h₀ (nerveVertex (op ⟨WithInitial.of ⦋0⦌⟩ :
      (AsSmall.{u+1} AugmentedSimplexCategory)ᵒᵖ)) rfl
  · intro k
    rw [term, AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    exact labels_component h₁ (nerveVertex (op ⟨WithInitial.of ⦋k+1⦌⟩ :
      (AsSmall.{u+1} AugmentedSimplexCategory)ᵒᵖ)) rfl
  · rw [RealizationLocalization.augmentation, RealizationLocalization.component,
      simplicialObjectAugmentationPoint, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact labels_component h₁ (nerveVertex (op ⟨WithInitial.star⟩ :
      (AsSmall.{u+1} AugmentedSimplexCategory)ᵒᵖ)) rfl
  · intro n
    apply strict_point _ n
    rw [AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc]
    have he := (contract_labels (simplicialObjectAugmentationInclusion ≫ labels.{u+1})).comp_right H
    rwa [SSet.const_comp, h₀] at he

private abbrev J := (SSet.uliftFunctor.{u+1,u}).obj (Δ[0] : SSet.{u}).op

private theorem point_evaluation (f : Δ[1] ⟶ printedPresheaves (Δ[0] : SSet.{u}))
    (s : J.{u} _⦋0⦌) : f ≫ presheaves.pointIso.hom = f ≫ evalAtVertex s spaces.{u} := by
  let e := isTerminalUliftOpPoint.{u+1,u}.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit
  change f ≫ (pre e.inv).app spaces ≫ unitNatIso.inv.app spaces = _
  rw [← Category.assoc, comp_unitNatIso_inv_app, uncurry_pre_app, comp_evalAtVertex,
    ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · exact isTerminalUliftOpPoint.{u+1,u}.hom_ext _ _
  · simp

private theorem point_lift (f : Δ[1] ⟶ printedPresheaves (Δ[0] : SSet.{u})) :
    uliftStdMapEquiv.{u+1,0} ⦋1⦌ _ f = f ≫ down.inv := by
  rw [uliftStdMapEquiv_apply]
  rfl

private theorem point_compare
    {a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})}
    (p : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj
      (printedPresheaves (Δ[0] : SSet.{u}))))
    (he : AreHomotopic (uliftStdMapEquiv.{u+1,0} ⦋1⦌ _ (augmentation p) ≫ presentation.hom)
      (augmentation a)) {n : ℕ} (ha : Realizes a) (hs : HasStrictCocones n a.forget)
    (s : J.{u} _⦋0⦌) : HasWeightedComparison n (evaluate p s) := by
  obtain ⟨F, G, g, hw, h⟩ := hasWeightedComparison_of_strictCocones ha hs
  refine ⟨F, G, g, hw, h.trans ?_⟩
  erw [augmentation_evaluate p s, ← point_evaluation]
  erw [point_lift, presentation, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] at he
  exact he.symm

/-- Unconditional test of the localization argument on a nonconstant
transformation. The apex is the actual transposition, and the connectivity
proof goes through the newly realized presheaf diagram, not through the
fact that the transposition itself is an isomorphism. -/
theorem moving_augmentation_connective :
    ∃ a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}),
      Realizes a ∧ term a 0 ≠ term a 1 ∧ (∀ k, IsEquivalenceEdge (term a k)) ∧
      augmentation a = SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge ∧
      ∀ n : ℕ, IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) := by
  obtain ⟨a, ha, h₀, h₁, he, hs⟩ := moving_diagram.{u}
  have h : ∀ k, IsEquivalenceEdge (term a k) := by
    intro k
    cases k with
    | zero =>
      rw [h₀]
      exact isEquivalenceEdge_yonedaEquiv_symm _
        (isIso_homMk_spacesEdge (𝟙 _) (simplicialGeometricWeakEquivalences.id_mem _))
    | succ k =>
      rw [h₁ k]
      let : IsIso swap.{u} := ⟨swap, swap_involutive, swap_involutive⟩
      exact isEquivalenceEdge_yonedaEquiv_symm _
        (isIso_homMk_spacesEdge swap (simplicialGeometricWeakEquivalences.of_isIso _))
  refine ⟨a, ha, ?_, h, he, ?_⟩
  · rw [h₀, h₁ 0]
    exact unit_ne_swap
  · intro n
    have adj := adjoint_iso presentation.{u}
    have ff := ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso presentation.{u}.inv)).1
    obtain ⟨p, _, _, hp⟩ := presheaf_replacement Δ[0] adj ff presentation_lex a ha n (fun k _ ↦ h k)
    exact isNConnective_augmentation_of_replacement adj presentation_lex a p hp n
      (point_compare p hp ha (hs n)) (detectsConnectivity n Δ[0] inferInstance _)
      (liftsConnectivity n Δ[0] inferInstance _)

end HigherToposTheory.SpacesSliceMapping.VertexExample
