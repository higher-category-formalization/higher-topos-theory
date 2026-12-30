module

import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
import Mathlib.CategoryTheory.Limits.Lattice
import all Examples.WeakExponentialGeneralCoherentMate
import all Examples.WeakExponentialCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import all HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection

/-!
Moving fixtures for the general realized localization and Cartesian multiplication
theorems in HTT Proposition A.3.6.15:

1. On the absolute marked simplicial model of `Cat∞`, `bifibrantRealization_isLocalization`
   and `quillenRealization_isLocalization` invert the non-isomorphism endpoint
   `Δ[0]♯ ⟶ Δ[1]♯` while keeping the flat interval collapse `Δ[1]♭ ⟶ Δ[0]♭`
   non-invertible.
2. On the four-element chain with the trivial model structure, `CartesianMultiplication`
   is constructed from `IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul` via
   `CartesianMultiplication.of_diagonalAdjunction`, assembles `ProductComparison`
   via `exists_productComparison_of_diagramIsLimit`, proves pointwise invertibility
   via `isIso_comparison` and `CartesianAt` via `cartesianAt`, derives bijectivity
   of `diagonalTest` at labels 0 and 2 on `movingInput`, and proves global
   `DiagonalEquivalences` on a moving Heyting-implication diagram `heytingInput`
   via `CartesianMultiplication.diagonalEquivalences`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open Opposite SSet HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.CatInfinityMarkedModel HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

section SimplicialModelLocalization

private abbrev lastVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ 0

private abbrev sharpEndpoint : sharp.obj (Δ[0] : SSet.{0}) ⟶ sharp.obj Δ[1] :=
  sharp.map lastVertex

private abbrev flatCollapse : flat.obj (Δ[1] : SSet.{0}) ⟶ flat.obj Δ[0] :=
  flat.map (stdSimplex.isTerminalObj₀.from Δ[1])

private theorem sharpEndpoint_not_iso : ¬ IsIso sharpEndpoint := by
  intro h
  let other := sharp.map (stdSimplex.δ.{0} (1 : Fin 2))
  have he : other ≫ inv sharpEndpoint = 𝟙 _ := by
    ext
  have h' : other = sharpEndpoint := by
    simpa using congrArg (· ≫ sharpEndpoint) he
  have hv := congrArg (fun f : sharp.obj (Δ[0] : SSet.{0}) ⟶ sharp.obj Δ[1] ↦
    SSet.yonedaEquiv f.hom (0 : Fin 1)) h'
  exact (by decide : (0 : Fin 2) ≠ 1) hv

private theorem sharpEndpoint_weakEquivalence (m : ModelCategory MarkedSSet.{0}) :
    letI := m
    weakEquivalences MarkedSSet.{0} = absoluteCartesianEquivalences →
      WeakEquivalence sharpEndpoint := by
  intro hW
  have hEnd : rightAnodyneExtensions lastVertex := by
    rw [lastVertex, stdSimplex.δ_zero_eq_const]
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last 1)
  rw [weakEquivalence_iff, hW]
  exact absoluteCartesianEquivalences_of_markedAnodyne _
    (markedAnodyne_sharp_map_of_rightAnodyne hEnd)

private theorem flatCollapse_not_weakEquivalence (m : ModelCategory MarkedSSet.{0}) :
    letI := m
    weakEquivalences MarkedSSet.{0} = absoluteCartesianEquivalences →
      ¬ WeakEquivalence flatCollapse := by
  intro hW hw
  rw [weakEquivalence_iff, hW] at hw
  have hCart : IsCartesianEquivalence
      (flatOverPointMap (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))) := by
    have heq : overPointFunctor.map flatCollapse =
        flatOverPointMap (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) := by
      ext1
      rfl
    change IsCartesianEquivalence (overPointFunctor.map flatCollapse) at hw
    rwa [heq] at hw
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    ((isCartesianEquivalence_flatOverPointMap_iff _).1 hCart)

local instance : EnrichedOrdinaryCategory SSet.{0} SharpEnrichment.{0} :=
  sharpEnrichedOrdinaryCategory

private theorem sharpModelLocalization {E : Type 1} [Category.{0} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{0} E] [IsLocallyPresentable.{0} E]
    {I G : MorphismProperty E} [IsSmall.{0} I] [IsSmall.{0} G]
    (hI : I.rlp = trivialFibrations E) (hG : G.rlp = fibrations E)
    (hM : IsSimplicialModelCategory.{0} E)
    {X₀ X₁ Y₀ Y₁ : E} (ep : X₀ ⟶ X₁) (fc : Y₀ ⟶ Y₁)
    (hw : WeakEquivalence ep) (hnw : ¬ WeakEquivalence fc) :
    let RB := realizationFunctor.{1,0,0} (bifibrantRealization hI hG)
    let RQ := realizationFunctor.{1,0,0} (quillenRealization hG hI hG (𝟭 E))
    RB.IsLocalization (weakEquivalences E) ∧
    RQ.IsLocalization (weakEquivalences E) ∧
    IsIso (RB.map ep) ∧ ¬ IsIso (RB.map fc) ∧
    IsIso (RQ.map ep) ∧ ¬ IsIso (RQ.map fc) := by
  let RB := realizationFunctor.{1,0,0} (bifibrantRealization hI hG)
  let RQ := realizationFunctor.{1,0,0} (quillenRealization hG hI hG (𝟭 E))
  have hLocB : RB.IsLocalization (weakEquivalences E) :=
    bifibrantRealization_isLocalization hI hG hM
  let adj : 𝟭 E ⊣ 𝟭 E := Adjunction.id
  have q : IsQuillenAdjunction adj := ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩
  have eqv : q.WeakEquivalenceCriterion := fun X Y _ _ f ↦ by
    have hf : (adj.homEquiv X Y).symm f = f := Category.comp_id (show X ⟶ Y from f)
    rw [hf]
  have hLocQ : RQ.IsLocalization (weakEquivalences E) :=
    quillenRealization_isLocalization q eqv hG hI hG hM
  let := hLocB
  let := hLocQ
  have hIsoB : IsIso (RB.map ep) :=
    Localization.inverts RB (weakEquivalences E) ep ((weakEquivalence_iff _).1 hw)
  have hIsoQ : IsIso (RQ.map ep) :=
    Localization.inverts RQ (weakEquivalences E) ep ((weakEquivalence_iff _).1 hw)
  have hNotB : ¬ IsIso (RB.map fc) := by
    intro hIso
    have hEdge : IsIso (homMk (Edge.mk' ((bifibrantRealization hI hG).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (AsSmall.up.map fc))))) :=
      isIso_of_same_edge ((nerve.edgeMk (AsSmall.up.map fc)).map
        (bifibrantRealization hI hG)) _ rfl hIso
    exact hnw ((bifibrantRealization_isIso_iff hI hG hM fc).1 hEdge)
  have hNotQ : ¬ IsIso (RQ.map fc) := by
    intro hIso
    have hEdge : IsIso (homMk (Edge.mk' ((quillenRealization hG hI hG (𝟭 E)).app
        (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map fc))))) :=
      isIso_of_same_edge ((nerve.edgeMk (AsSmall.up.map fc)).map
        (quillenRealization hG hI hG (𝟭 E))) _ rfl hIso
    exact hnw ((quillenRealization_isIso_iff q eqv hG hI hG hM fc).1 hEdge)
  exact ⟨hLocB, hLocQ, hIsoB, hNotB, hIsoQ, hNotQ⟩

/-- Both `bifibrantRealization_isLocalization` and `quillenRealization_isLocalization`
present the weak-equivalence localization of the marked simplicial model: they
invert the non-isomorphism `Δ[0]♯ ⟶ Δ[1]♯` while leaving `Δ[1]♭ ⟶ Δ[0]♭`
non-invertible. -/
example : ¬ IsIso sharpEndpoint ∧
    ∃ (m : ModelCategory SharpEnrichment.{0}) (I G : MorphismProperty SharpEnrichment.{0}),
      letI := m
      ∃ (_hp : IsLocallyPresentable.{0} SharpEnrichment.{0})
        (_hi : IsSmall.{0} I) (_hg : IsSmall.{0} G)
        (hI : I.rlp = trivialFibrations SharpEnrichment.{0})
        (hG : G.rlp = fibrations SharpEnrichment.{0}),
        let RB := realizationFunctor.{1,0,0} (bifibrantRealization hI hG)
        let RQ := realizationFunctor.{1,0,0}
          (quillenRealization hG hI hG (𝟭 SharpEnrichment.{0}))
        RB.IsLocalization (weakEquivalences SharpEnrichment.{0}) ∧
        RQ.IsLocalization (weakEquivalences SharpEnrichment.{0}) ∧
        IsIso (RB.map sharpEndpoint) ∧ ¬ IsIso (RB.map flatCollapse) ∧
        IsIso (RQ.map sharpEndpoint) ∧ ¬ IsIso (RQ.map flatCollapse) := by
  obtain ⟨M, G, _, hW, _, _, hM, hP, hIs, hGs, hI, hG, _⟩ :=
    exists_absoluteSimplicialModelNerveIso.{0}
  exact ⟨sharpEndpoint_not_iso, M, cofibrationGenerators, G, hP, hIs, hGs, hI, hG,
    @sharpModelLocalization SharpEnrichment.{0} _ M _ hP cofibrationGenerators G hIs hGs hI hG hM
      _ _ _ _ sharpEndpoint flatCollapse
      (sharpEndpoint_weakEquivalence M hW) (flatCollapse_not_weakEquivalence M hW)⟩

end SimplicialModelLocalization

section FourElementChain

local instance : ModelCategory A := trivialModelStructure A
private abbrev R := realizationFunctor.{2,2,2} r
private abbrev val (W : C.HomotopyCategory) : A := nerveEquiv (HomotopyCategory.objEquiv W)

private theorem chainHom {W V : C.HomotopyCategory} (f : W ⟶ V) : val W ≤ val V := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  exact leOfHom (nerve.homEquiv e)

private def chainMap {W V : C.HomotopyCategory} (h : val W ≤ val V) : W ⟶ V :=
  homMk (nerve.homEquiv.symm (homOfLE h))

private instance movingLocalization : R.IsLocalization (weakEquivalences A) := by
  have : R.IsEquivalence := by
    refine ⟨⟨fun _ ↦ Subsingleton.elim _ _⟩,
      ⟨fun f ↦ ⟨homOfLE (chainHom f), chainHomExt _ _⟩⟩, ⟨fun W ↦ ⟨val W, ⟨?_⟩⟩⟩⟩
    exact ⟨chainMap le_rfl, chainMap le_rfl, chainHomExt _ _, chainHomExt _ _⟩
  exact CategoryTheory.Functor.IsLocalization.of_isEquivalence _ _ (by rfl)

private instance : Mono (opFunctor.map (nerveProdComparison A A) ≫ (nerveOpIso (A × A)).inv) where
  right_cancellation {Z} g h eq := by
    have hInv : nerveProdComparison A A ≫
        lift (nerveMap (CategoryTheory.Prod.fst A A)) (nerveMap (CategoryTheory.Prod.snd A A)) =
        𝟙 (C ⊗ C) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp]
        apply SSet.hom_ext
        rintro ⟨n⟩
        apply ConcreteCategory.hom_ext
        intro x
        apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
        intro i
        rfl
      · rw [Category.assoc, lift_snd, Category.id_comp]
        apply SSet.hom_ext
        rintro ⟨n⟩
        apply ConcreteCategory.hom_ext
        intro x
        apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
        intro i
        rfl
    have eq' : g ≫ opFunctor.map (nerveProdComparison A A) =
        h ≫ opFunctor.map (nerveProdComparison A A) := by
      rw [← cancel_mono (nerveOpIso (A × A)).inv, Category.assoc, Category.assoc]
      exact eq
    have hCancel := congrArg (· ≫ opFunctor.map
      (lift (nerveMap (CategoryTheory.Prod.fst A A)) (nerveMap (CategoryTheory.Prod.snd A A)))) eq'
    simpa only [Category.assoc, ← opFunctor.map_comp, hInv, opFunctor.map_id,
      Category.comp_id] using hCancel

/-- The diagonal on the four-element chain nerve is left adjoint to `mul`. -/
private theorem movingDiagonalAdjunction :
    IsQuasicategoryLeftAdjoint (lift (𝟙 C) (𝟙 C)) mul := by
  let : (C ⊗ C).Quasicategory := quasicategory_tensor
  let : Quiver.IsThin (A × A)ᵒᵖ :=
    fun _ _ ↦ ⟨fun _ _ ↦ Quiver.Hom.unop_inj
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  apply adjoint_of_edge_iff_from_poset
    (opFunctor.map (nerveProdComparison A A) ≫ (nerveOpIso (A × A)).inv)
  intro z y
  have hMul : nerveEquiv (mul.app (op ⦋0⦌) y) = min (nerveEquiv y.1) (nerveEquiv y.2) := by
    simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  constructor
  · rintro ⟨e⟩
    have h₁ : nerveEquiv z ≤ nerveEquiv y.1 := by
      have e₁ : C.Edge z y.1 := Edge.mk ((fst C C).app (op ⦋1⦌) e.edge)
        (congrArg Prod.fst e.src_eq) (congrArg Prod.fst e.tgt_eq)
      exact leOfHom (nerve.homEquiv e₁)
    have h₂ : nerveEquiv z ≤ nerveEquiv y.2 := by
      have e₂ : C.Edge z y.2 := Edge.mk ((snd C C).app (op ⦋1⦌) e.edge)
        (congrArg Prod.snd e.src_eq) (congrArg Prod.snd e.tgt_eq)
      exact leOfHom (nerve.homEquiv e₂)
    exact ⟨nerve.homEquiv.symm (homOfLE ((le_min h₁ h₂).trans hMul.ge))⟩
  · rintro ⟨e⟩
    have hle : nerveEquiv z ≤ min (nerveEquiv y.1) (nerveEquiv y.2) :=
      (leOfHom (nerve.homEquiv e)).trans hMul.le
    let e₁ : C.Edge z y.1 := nerve.homEquiv.symm (homOfLE (hle.trans (min_le_left _ _)))
    let e₂ : C.Edge z y.2 := nerve.homEquiv.symm (homOfLE (hle.trans (min_le_right _ _)))
    exact ⟨Edge.mk (e₁.edge, e₂.edge)
      (Prod.ext e₁.src_eq e₂.src_eq) (Prod.ext e₁.tgt_eq e₂.tgt_eq)⟩

/-- `CartesianMultiplication` obtained from `movingDiagonalAdjunction` via
`CartesianMultiplication.of_diagonalAdjunction` (no hand-crafted projections). -/
private def movingCM : CartesianMultiplication mul :=
  (CartesianMultiplication.of_diagonalAdjunction movingDiagonalAdjunction).some

private theorem hom_ext_nerve_of_vertices {X : SSet.{2}} {φ ψ : X ⟶ C}
    (h0 : ∀ v : X _⦋0⦌, φ.app (op ⦋0⦌) v = ψ.app (op ⦋0⦌) v) : φ = ψ := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  let c : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n i
  have hφ := ConcreteCategory.congr_hom (φ.naturality c.op) s
  have hψ := ConcreteCategory.congr_hom (ψ.naturality c.op) s
  exact congrArg (fun a : C _⦋0⦌ ↦ a.obj 0) (hφ.symm.trans ((h0 (X.map c.op s)).trans hψ))

private theorem diagramHomExt {V W : ((ihom J).obj C).HomotopyCategory} (f g : V ⟶ W) : f = g := by
  obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  suffices h : e₁ = e₂ by rw [h]
  apply SSet.Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  have uncurry_inj {a b : (Δ[1] : SSet.{2}) ⟶ (ihom J).obj C}
      (hab : uncurry a = uncurry b) : a = b := by
    rw [← curry_uncurry a, ← curry_uncurry b, hab]
  apply uncurry_inj
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv J C).surjective
    (HomotopyCategory.objEquiv V)
  obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv J C).surjective
    (HomotopyCategory.objEquiv W)
  let d₁ : DiagramEdge F G := Edge.mk e₁.edge (e₁.src_eq.trans hF.symm) (e₁.tgt_eq.trans hG.symm)
  let d₂ : DiagramEdge F G := Edge.mk e₂.edge (e₂.src_eq.trans hF.symm) (e₂.tgt_eq.trans hG.symm)
  change diagramEdgeCylinder d₁ = diagramEdgeCylinder d₂
  apply hom_ext_nerve_of_vertices
  rintro ⟨j, k⟩
  have hk_cases : stdSimplex.obj₀Equiv k = 0 ∨ stdSimplex.obj₀Equiv k = 1 := by
    generalize stdSimplex.obj₀Equiv k = i
    fin_cases i <;> simp
  rcases hk_cases with hk | hk
  · have hk₀ : k = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective hk
    subst hk₀
    have hι : (SSet.ι₀ : J ⟶ J ⊗ Δ[1]).app (op ⦋0⦌) j = (j, stdSimplex.obj₀Equiv.symm 0) := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₀_fst (X := J)) _) j
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₀_snd (X := J)) _) j
      refine Prod.ext h₁ (h₂.trans ?_)
      change (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [stdSimplex.δ_one_eq_const, SSet.const_app]
      change (Δ[1] : SSet.{2}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
      simp
    rw [← hι]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((diagramEdgeCylinder_ι₀ d₁).trans (diagramEdgeCylinder_ι₀ d₂).symm) _) j
  · have hk₁ : k = stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective hk
    subst hk₁
    have hι : (SSet.ι₁ : J ⟶ J ⊗ Δ[1]).app (op ⦋0⦌) j = (j, stdSimplex.obj₀Equiv.symm 1) := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₁_fst (X := J)) _) j
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₁_snd (X := J)) _) j
      refine Prod.ext h₁ (h₂.trans ?_)
      change (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [stdSimplex.δ_zero_eq_const, SSet.const_app]
      change (Δ[1] : SSet.{2}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
      simp
    rw [← hι]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((diagramEdgeCylinder_ι₁ d₁).trans (diagramEdgeCylinder_ι₁ d₂).symm) _) j

private def movingDiagramIsLimit (d : ModelDiagram A A) :
    IsLimit (BinaryFan.mk
      (homMk (CartesianMultiplication.diagramFirstProjection.{2,2,2,2} movingCM d r))
      (homMk (CartesianMultiplication.diagramSecondProjection.{2,2,2,2} movingCM d r))) := by
  let Z₁ := nerveMap (first (A := I)) ≫ ModelDiagram.realizedZ.{2,2,2,2} d r
  let Y₂ := nerveMap (second (A := I)) ≫ ModelDiagram.realizedY.{2,2,2,2} d r
  let T := ModelDiagram.productDiagram.{2,2,2,2} d r mul
  refine BinaryFan.isLimitMk (fun s ↦ ?_)
    (fun _ ↦ diagramHomExt _ _) (fun _ ↦ diagramHomExt _ _) (fun _ _ _ _ ↦ diagramHomExt _ _)
  let pt := s.pt
  let w : ((ihom J).obj C) _⦋0⦌ := HomotopyCategory.objEquiv pt
  let F : J ⟶ C := (functionSpaceVertexEquiv J C).symm w
  have hwF : HomotopyCategory.mk (diagramVertex F) = pt :=
    (congrArg HomotopyCategory.mk ((functionSpaceVertexEquiv J C).apply_symm_apply w)).trans
      (HomotopyCategory.objEquiv.left_inv pt)
  let F₀ := (nerveFunctor.preimage (X := Cat.of (Index I)) (Y := Cat.of A) F).toFunctor
  have hF₀ : nerveMap F₀ = F := nerveFunctor.map_preimage _
  let T₀ := (nerveFunctor.preimage (X := Cat.of (Index I)) (Y := Cat.of A) T).toFunctor
  have hT₀ : nerveMap T₀ = T := nerveFunctor.map_preimage _
  let valA (x : Cat.of A) : A := x
  have hle (idx : Index I) : valA (F₀.obj idx) ≤ valA (T₀.obj idx) := by
    let j : J _⦋0⦌ := nerveEquiv.symm idx
    let ev := mapHomotopyCategory (PointwiseIsomorphisms.evaluation J C j)
    have h₁ := chainHom (ev.map (eqToHom hwF ≫ s.fst))
    have h₂ := chainHom (ev.map (eqToHom hwF ≫ s.snd))
    have hvF : val (ev.obj (HomotopyCategory.mk (diagramVertex F))) = valA (F₀.obj idx) := by
      change nerveEquiv ((PointwiseIsomorphisms.evaluation J C j).app (op ⦋0⦌) (diagramVertex F)) = _
      rw [atVertex_diagram F j, ← hF₀]
      rfl
    have hvZ : val (ev.obj (HomotopyCategory.mk (diagramVertex Z₁))) =
        nerveEquiv (Z₁.app (op ⦋0⦌) j) := by
      change nerveEquiv ((PointwiseIsomorphisms.evaluation J C j).app (op ⦋0⦌) (diagramVertex Z₁)) = _
      rw [atVertex_diagram Z₁ j]
    have hvY : val (ev.obj (HomotopyCategory.mk (diagramVertex Y₂))) =
        nerveEquiv (Y₂.app (op ⦋0⦌) j) := by
      change nerveEquiv ((PointwiseIsomorphisms.evaluation J C j).app (op ⦋0⦌) (diagramVertex Y₂)) = _
      rw [atVertex_diagram Y₂ j]
    have hvT : valA (T₀.obj idx) = min (nerveEquiv (Z₁.app (op ⦋0⦌) j))
        (nerveEquiv (Y₂.app (op ⦋0⦌) j)) := by
      have hTj : nerveEquiv (T.app (op ⦋0⦌) j) = valA (T₀.obj idx) := by
        rw [← hT₀]; rfl
      rw [← hTj]
      simp only [T, ModelDiagram.productDiagram, mul, NatTrans.comp_app,
        ConcreteCategory.comp_apply, lift_app_value, nerveProdComparison_app]
      rfl
    rw [hvF, hvZ] at h₁
    rw [hvF, hvY] at h₂
    rw [hvT]
    exact le_min h₁ h₂
  let α : F₀ ⟶ T₀ :=
    { app := fun idx ↦ (homOfLE (hle idx) : valA (F₀.obj idx) ⟶ valA (T₀.obj idx))
      naturality := fun {x₁ x₂} _ ↦
        (Subsingleton.elim (α := valA (F₀.obj x₁) ⟶ valA (T₀.obj x₂)) _ _) }
  let e : DiagramEdge F T :=
    diagramEdgeOfCylinder (nerveNatTransCylinder α)
      ((ι₀_nerveNatTransCylinder α).trans hF₀)
      ((ι₁_nerveNatTransCylinder α).trans hT₀)
  exact eqToHom hwF.symm ≫ homMk e

local notation "Q" => MorphismProperty.Q (weakEquivalences A)

private instance (W : A) : IsFibrant W := (isFibrant_iff W).2 (trivialModelStructure_fibration _ _)

/-- The weak equivalences of the trivial model structure are the isomorphisms,
so the identity is a localization. -/
private instance : (𝟭 A).IsLocalization (weakEquivalences A) :=
  Functor.IsLocalization.for_id _ fun _ _ _ h ↦ h

private instance : (Q).IsEquivalence := by
  have : (Q ⋙ Localization.Construction.lift (𝟭 A)
      (Localization.inverts (𝟭 A) (weakEquivalences A))).IsEquivalence := by
    rw [Localization.Construction.fac]
    infer_instance
  exact Functor.isEquivalence_of_comp_right (Q) (Localization.Construction.lift (𝟭 A)
    (Localization.inverts (𝟭 A) (weakEquivalences A)))

private theorem localizedLE {V W : A} (f : (Q).obj V ⟶ (Q).obj W) : V ≤ W :=
  leOfHom ((Q).preimage f)

private theorem localizedExt {V W : A} (f g : (Q).obj V ⟶ (Q).obj W) : f = g := by
  rw [← (Q).map_preimage f, ← (Q).map_preimage g,
    Subsingleton.elim ((Q).preimage f) ((Q).preimage g)]

private theorem chainPresentsProduct {P₀ Z₀ Y₀ : A} (f : P₀ ⟶ Z₀) (g : P₀ ⟶ Y₀)
    (hP : P₀ = min Z₀ Y₀) : PresentsHomotopyProduct f g := by
  have hc : IsLimit (BinaryFan.mk f g) :=
    BinaryFan.isLimitMk
      (fun s ↦ homOfLE ((le_min (leOfHom s.fst) (leOfHom s.snd)).trans hP.ge))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨mapIsLimitOfPreservesOfIsLimit (Q) f g hc⟩

private theorem movingWeak (a : A) (ha : ∀ w : Fin 4, min w a.down ≤ 1 → w ≤ a.down.rev) :
    ModelWeakExponential (movingInput.fst.app (diagonal a)) (movingInput.snd.app (diagonal a))
      (movingInput.eval.app (diagonal a)) := by
  obtain ⟨hQ⟩ := chainPresentsProduct (movingInput.fst.app (diagonal a))
    (movingInput.snd.app (diagonal a)) rfl
  refine ⟨hQ, ?_⟩
  intro W V l s hv
  obtain ⟨hv⟩ := hv
  refine ⟨fun f g _ ↦ localizedExt f g, ?_⟩
  intro g
  let x : min W a ⟶ W := homOfLE (min_le_left _ _)
  let y : min W a ⟶ a := homOfLE (min_le_right _ _)
  have le : min W a ≤ V := localizedLE (BinaryFan.IsLimit.lift hv ((Q).map x) ((Q).map y))
  exact ⟨(Q).map (homOfLE (ha W.down (le.trans (localizedLE g)))), localizedExt _ _⟩

/-- At the moving labels 0 and 2, `movingCM` (built from `movingDiagonalAdjunction`)
assembles `ProductComparison`, proves `hp` via `isIso_comparison` and `CartesianAt`
via `cartesianAt`, and derives bijectivity of `diagonalTest` from the model weak
exponential. -/
example : ∃ (p : ProductComparison.{2,2,2,2} movingInput r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C a)))),
    (∀ W, Function.Bijective (p.diagonalTest hp (ULift.up 0) W)) ∧
    (∀ W, Function.Bijective (p.diagonalTest hp (ULift.up 2) W)) := by
  obtain ⟨p, hfst, hsnd⟩ :=
    CartesianMultiplication.exists_productComparison_of_diagramIsLimit.{2,2,2,2}
      movingCM movingInput r (movingDiagramIsLimit movingInput)
  have hprod : ∀ i : Index A, PresentsHomotopyProduct (movingInput.fst.app i)
      (movingInput.snd.app i) :=
    fun i ↦ chainPresentsProduct (movingInput.fst.app i) (movingInput.snd.app i) rfl
  have hp : ∀ j, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C j))) :=
    fun j ↦ CartesianMultiplication.isIso_comparison.{2,2,2,2} movingCM p j
      (congrArg (fun e ↦ homMk (DiagramEdge.component e j)) hfst)
      (congrArg (fun e ↦ homMk (DiagramEdge.component e j)) hsnd) (hprod _)
  refine ⟨p, hp, fun W ↦ ?_, fun W ↦ ?_⟩
  · exact p.diagonalTest_bijective hp _
      (CartesianMultiplication.cartesianAt.{2,2,2,2} movingCM p _
        (congrArg (fun e ↦ homMk (DiagramEdge.component e _)) hfst)
        (congrArg (fun e ↦ homMk (DiagramEdge.component e _)) hsnd))
      (movingWeak _ (by decide)).localized W
  · exact p.diagonalTest_bijective hp _
      (CartesianMultiplication.cartesianAt.{2,2,2,2} movingCM p _
        (congrArg (fun e ↦ homMk (DiagramEdge.component e _)) hfst)
        (congrArg (fun e ↦ homMk (DiagramEdge.component e _)) hsnd))
      (movingWeak _ (by decide)).localized W

private def heytingZ : Aᵒᵖ ⥤ A where
  obj a := implication a.unop (ULift.up 1)
  map {a b} f := homOfLE (by
    have hab : b.unop ≤ a.unop := leOfHom f.unop
    exact (minimum_gc b.unop (implication a.unop (ULift.up 1)) (ULift.up 1)).1
      ((min_le_min le_rfl hab).trans
        ((minimum_gc a.unop (implication a.unop (ULift.up 1)) (ULift.up 1)).2 le_rfl)))

private def heytingInput : ModelDiagram A A where
  X := ULift.up 1
  Y := 𝟭 A
  Z := heytingZ
  P := ((first ⋙ heytingZ).prod' second) ⋙ minimum
  fst := { app := fun _ ↦ homOfLE (min_le_left _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  snd := { app := fun _ ↦ homOfLE (min_le_right _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  eval := { app := fun i ↦ homOfLE (by
              change min (implication (OrderDual.ofDual i.val.1) (ULift.up 1)) i.val.2 ≤ ULift.up 1
              have hi : i.val.2 ≤ OrderDual.ofDual i.val.1 := i.property
              exact (min_le_min le_rfl hi).trans
                ((minimum_gc (OrderDual.ofDual i.val.1) _ (ULift.up 1)).2 le_rfl))
            naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem heytingWeak (a : A) :
    ModelWeakExponential (heytingInput.fst.app (diagonal a)) (heytingInput.snd.app (diagonal a))
      (heytingInput.eval.app (diagonal a)) := by
  obtain ⟨hQ⟩ := chainPresentsProduct (heytingInput.fst.app (diagonal a))
    (heytingInput.snd.app (diagonal a)) rfl
  refine ⟨hQ, ?_⟩
  intro W V l s hv
  obtain ⟨hv⟩ := hv
  refine ⟨fun f g _ ↦ localizedExt f g, ?_⟩
  intro g
  let x : min W a ⟶ W := homOfLE (min_le_left _ _)
  let y : min W a ⟶ a := homOfLE (min_le_right _ _)
  have le : min W a ≤ V := localizedLE (BinaryFan.IsLimit.lift hv ((Q).map x) ((Q).map y))
  have hImp : W ≤ implication a (ULift.up 1) :=
    (minimum_gc a W (ULift.up 1)).1 (le.trans (localizedLE g))
  exact ⟨(Q).map (homOfLE hImp), localizedExt _ _⟩

/-- On the moving Heyting-implication diagram (`Z(0) = 3 ≠ 1 = Z(2)`),
`CartesianMultiplication.diagonalEquivalences` proves global `DiagonalEquivalences`
for a genuinely nonconstant diagonal mate family. -/
example : ∃ (p : ProductComparison.{2,2,2,2} heytingInput r mul)
    (hp : ∀ j, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C j)))),
    let x := ModelDiagram.realizedX.{2,2,2,2} heytingInput r
    let matePt := p.matePoint hp (chosen.exponential x)
      (chosen.realizedEndMate.{2,2,2,2} heytingInput r)
    let m := fun i : Fin 4 ↦ MappingEnd.edgeAt matePt
      (SSet.Edge.id (X := nerve Iᵒᵖ) (nerveEquiv.symm (op (ULift.up (ULift.up i) : I)))).edge
    m 0 ≠ m 2 ∧ DiagonalEquivalences matePt := by
  obtain ⟨p, hfst, hsnd⟩ :=
    CartesianMultiplication.exists_productComparison_of_diagramIsLimit.{2,2,2,2}
      movingCM heytingInput r (movingDiagramIsLimit heytingInput)
  have hprod : ∀ i : Index A, PresentsHomotopyProduct (heytingInput.fst.app i)
      (heytingInput.snd.app i) :=
    fun i ↦ chainPresentsProduct (heytingInput.fst.app i) (heytingInput.snd.app i) rfl
  have hfst' : ∀ j, homMk (DiagramEdge.component p.firstProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramFirstProjection.{2,2,2,2} movingCM heytingInput r) j) :=
    fun j ↦ congrArg (fun e ↦ homMk (DiagramEdge.component e j)) hfst
  have hsnd' : ∀ j, homMk (DiagramEdge.component p.secondProjection j) =
      homMk (DiagramEdge.component
        (CartesianMultiplication.diagramSecondProjection.{2,2,2,2} movingCM heytingInput r) j) :=
    fun j ↦ congrArg (fun e ↦ homMk (DiagramEdge.component e j)) hsnd
  let hp : ∀ j, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C j))) :=
    fun j ↦ CartesianMultiplication.isIso_comparison.{2,2,2,2} movingCM p j
      (hfst' j) (hsnd' j) (hprod _)
  refine ⟨p, hp, ?_⟩
  intro x matePt m
  refine ⟨?_, CartesianMultiplication.diagonalEquivalences.{2,2,2,2} movingCM p
    hfst' hsnd' hprod chosen (fun a ↦ (heytingWeak a).localized)⟩
  have hSrc (i : Fin 4) : C.δ 1 (m i) =
      nerveEquiv.symm (implication (ULift.up i : A) (ULift.up 1)) := by
    obtain ⟨_, _, _, _, f, _, hf, _⟩ := p.matePoint_transposes hp chosen (ULift.up i)
    change f.edge = m i at hf
    rw [← hf]
    refine f.src_eq.trans ?_
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  intro hEq
  have h02 := (hSrc 0).symm.trans ((congrArg (C.δ 1) hEq).trans (hSrc 2))
  have hVal : (implication (ULift.up 0 : A) (ULift.up 1)).down =
      (implication (ULift.up 2 : A) (ULift.up 1)).down :=
    congrArg (fun v ↦ (nerveEquiv v).down) h02
  exact (by decide : (3 : Fin 4) ≠ 1) hVal

end FourElementChain

end
