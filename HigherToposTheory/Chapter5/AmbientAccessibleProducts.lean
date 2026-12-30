module

public import HigherToposTheory.Chapter5.AccessibleProducts
public import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization

/-!
# Small products of accessible ∞-categories at an ambient universe

[HTT Lemma 5.4.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467) (April 9, 2017,
printed p. 449), first clause: a small product of accessible ∞-categories is accessible.

`AccessibleProducts` proves it for quasicategories in `SSet.{u + 1}`
(`AccessibleProducts.isAccessibleQuasicategory_pi`). The proof there uses no feature of that
universe beyond containing the `u`-small indexing posets, so it applies verbatim to
quasicategories in `SSet.{max (u + 1) w}`, families indexed by a `u`-small type in that
universe, and accessibility at smallness universe `u`. This module records that version. The only
change is that raising the accessibility rank (HTT Proposition 5.4.2.9) uses the version for
locally small quasicategories in any universe
(`IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general`).

The second clause of Lemma 5.4.7.2 (accessible functors into a product are detected by the
projections) is `AccessibleProducts.isAccessibleFunctor_pi_iff`, which is already stated in every
universe.

## Main results

* `AccessibleProducts.isKappaAccessibleQuasicategory_pi_ambient`
* `AccessibleProducts.isAccessibleQuasicategory_pi_ambient`
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory

namespace AccessibleProducts

noncomputable section

private def nerveULiftIsoAmbient (P : Type u) [PartialOrder P] :
    nerve (ULift.{max (u + 1) w} P) ≅ (SSet.uliftFunctor.{max (u + 1) w, u}).obj (nerve P) :=
  NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
    { toFun c := ULift.up (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (c.obj i).down)
        (fun i ↦
          let h : c.obj i.castSucc ≤ c.obj i.succ :=
            leOfHom (c.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
          homOfLE (show (c.obj i.castSucc).down ≤ (c.obj i.succ).down from h)))
      invFun c := ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (c.down.obj i))
        (fun i ↦
          let h : c.down.obj i.castSucc ≤ c.down.obj i.succ :=
            leOfHom (c.down.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
          homOfLE (show ULift.up.{max (u + 1) w, u} (c.down.obj i.castSucc) ≤
            ULift.up.{max (u + 1) w, u} (c.down.obj i.succ) from h))
      left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
      right_inv c := ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)) })
    (by
      rintro ⟨d₁⟩ ⟨d₂⟩ f
      induction d₁ using SimplexCategory.rec with | _ n₁ =>
      induction d₂ using SimplexCategory.rec with | _ n₂ =>
      apply ConcreteCategory.hom_ext
      intro c
      exact ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)))

private structure ProductPosetAmbient {I : Type (max (u + 1) w)} (P : I → Type u) where
  val : ∀ i, P i

private instance {I : Type (max (u + 1) w)} {P : I → Type u} [∀ i, PartialOrder (P i)] :
    PartialOrder (ProductPosetAmbient P) where
  le a b := ∀ i, a.val i ≤ b.val i
  le_refl a i := le_rfl
  le_trans _ _ _ h1 h2 i := le_trans (h1 i) (h2 i)
  le_antisymm a b h1 h2 := by
    cases a; cases b; congr; funext i; exact le_antisymm (h1 i) (h2 i)

private theorem small_productPosetAmbient {I : Type (max (u + 1) w)} [Small.{u} I] (P : I → Type u) :
    Small.{u} (ProductPosetAmbient P) :=
  small_of_injective (f := ProductPosetAmbient.val) (fun a b h ↦ by cases a; cases b; cases h; rfl)

private theorem small_nerve_of_smallAmbient {P : Type (max (u + 1) w)} [PartialOrder P] [Small.{u} P] :
    FunctorToTypes.Small.{u} (nerve P) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows P n)
    apply small_of_injective (f := fun (x : ComposableArrows P n) (i : Fin (n + 1)) ↦ x.obj i)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (by subsingleton)

/-! ### `κ`-accessibility and accessibility of products -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.4.7.2, first clause, at a fixed rank, ambient universe.** If `{C i}` is a
`u`-small family of `κ`-accessible quasicategories in `SSet.{max (u + 1) w}` with
`|I| < κ`, then the product `∏ᶜ C` is `κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_pi_ambient {I : Type (max (u + 1) w)} [Small.{u} I]
    {C : I → SSet.{max (u + 1) w}} {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hI : HasCardinalLT I κ)
    (hAcc : ∀ i, IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} (C i) κ) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} (∏ᶜ C) κ := by
  classical
  have hCol (i : I) : HasSmallKappaFilteredColimits.{max (u + 1) w, u, u} (C i) κ := (hAcc i).1
  have hQ (i : I) : (C i).Quasicategory := (hCol i).quasicategory
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors hQ
  choose B hBq hBs f hfFF hComp hGen using fun i ↦ (hAcc i).2
  let : ∀ i, FunctorToTypes.Small.{u} (B i) := hBs
  refine ⟨hasSmallKappaFilteredColimits_pi hκ hCol, ∏ᶜ B, quasicategory_pi_of_factors hBq,
    small_pi_simplicialSet B, Limits.Pi.map f, isFullyFaithful_piMap hBq hQ hfFF, ?_, ?_⟩
  · intro b
    refine isKappaCompactObject_pi_of_projections hκ hI hCol _ fun i ↦ ?_
    have hπ : (Pi.π C i).app (op ⦋0⦌) ((Limits.Pi.map f).app (op ⦋0⦌) b) =
        (f i).app (op ⦋0⦌) ((Pi.π B i).app (op ⦋0⦌) b) :=
      ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π f i) (op ⦋0⦌)) b
    rw [hπ]
    exact hComp i _
  · intro x
    -- Replace each factor's `κ`-filtered colimit index by a cofinal `κ`-filtered poset `P i : Type u`.
    have hFactor (i : I) :
        ∃ (P : Type u) (_ : PartialOrder P)
          (_ : ∀ U : Set P, HasCardinalLT U κ → ∃ b : P, ∀ a ∈ U, a ≤ b)
          (d : nerve (ULift.{max (u + 1) w} P) ⟶ B i)
          (c : simplicialRightCone (nerve (ULift.{max (u + 1) w} P)) ⟶ C i),
          simplicialRightConeDiagram.app _ ≫ c = d ≫ f i ∧ IsColimitDiagram c ∧
            Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex _)) ≅
              HomotopyCategory.mk ((Pi.π C i).app (op ⦋0⦌) x)) := by
      let : (C i).Quasicategory := hQ i
      obtain ⟨K, hKs, hKf, dK, cK, hcd, hcK, hIso⟩ := hGen i ((Pi.π C i).app (op ⦋0⦌) x)
      let : FunctorToTypes.Small.{u} K := hKs
      let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
      let eK : (SSet.uliftFunctor.{max (u + 1) w, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, max (u + 1) w} K
      have hK₀ : IsKappaFiltered K₀ κ := by
        have h1 : IsKappaFiltered ((SSet.uliftFunctor.{max (u + 1) w, u}).obj K₀) κ :=
          (isKappaFiltered_iff_of_iso eK κ).2 hKf
        exact (isKappaFiltered_iff_shared _ _).2
          ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K₀ κ).1
            ((isKappaFiltered_iff_shared _ _).1 h1))
      obtain ⟨P, hPP, j₀, hPub, hj₀⟩ := exists_cofinal_filteredPoset hK₀
      let : PartialOrder P := hPP
      let uMap : nerve (ULift.{max (u + 1) w} P) ⟶ K :=
        (nerveULiftIsoAmbient P).hom ≫ (SSet.uliftFunctor.{max (u + 1) w, u}).map j₀ ≫ eK.hom
      have huCof : IsCofinal uMap :=
        (isCofinal_of_isIso (nerveULiftIsoAmbient P).hom).comp
          (((isCofinal_cofinalLift_iff j₀).2 hj₀).comp (isCofinal_of_isIso eK.hom))
      refine ⟨P, hPP, hPub, uMap ≫ dK, simplicialRightConeFunctor.map uMap ≫ cK, ?_,
        (huCof.isColimitDiagram_reindex_iff cK).2 hcK, ?_⟩
      · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality uMap, Category.assoc, hcd,
          Category.assoc]
        rfl
      · have hApex : (simplicialRightConeFunctor.map uMap ≫ cK).app (op ⦋0⦌)
            (simplicialRightConeVertex (nerve (ULift.{max (u + 1) w} P))) =
            cK.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
          have hp : simplicialRightConePoint.app (nerve (ULift.{max (u + 1) w} P)) ≫
              simplicialRightConeFunctor.map uMap = simplicialRightConePoint.app K :=
            (simplicialJoinInr_naturality uMap (𝟙 (Δ[0] : SSet.{max (u + 1) w}))).trans (Category.id_comp _)
          exact congrArg SSet.yonedaEquiv (by
            change (simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map uMap) ≫ cK = _
            rw [hp])
        rw [hApex]
        exact hIso
    choose P hPP hPub dP cP hcdP hcP hIsoP using hFactor
    let : ∀ i, PartialOrder (P i) := hPP
    -- Assemble the product poset `ProductPosetAmbient P` (which is `u`-small and `κ`-filtered).
    let ProdP : Type (max (u + 1) w) := ProductPosetAmbient P
    have : Small.{u} ProdP := small_productPosetAmbient P
    have hProdUB : ∀ U : Set ProdP, HasCardinalLT U κ → ∃ b : ProdP, ∀ a ∈ U, a ≤ b := by
      intro U hU
      have hCoord (i : I) : ∃ b : P i, ∀ a ∈ U, a.val i ≤ b := by
        have hIm : HasCardinalLT ((fun q : ProdP ↦ q.val i) '' U) κ :=
          hU.of_surjective (fun a ↦ ⟨a.1.val i, a.1, a.2, rfl⟩)
            (by rintro ⟨y, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)
        obtain ⟨b, hb⟩ := hPub i _ hIm
        exact ⟨b, fun a ha ↦ hb (a.val i) ⟨a, ha, rfl⟩⟩
      choose b hb using hCoord
      exact ⟨⟨b⟩, fun a ha i ↦ hb i a ha⟩
    have hProdFilt : IsKappaFiltered (nerve ProdP) κ :=
      (isKappaFiltered_nerve_iff hκ).2 hProdUB
    have hProdDir : IsDirectedOrder ProdP := by
      refine ⟨fun a b ↦ ?_⟩
      have hPair : HasCardinalLT ({a, b} : Set ProdP) κ :=
        hasCardinalLT_of_finite _ _ hκ.aleph0_le
      obtain ⟨c, hc⟩ := hProdUB {a, b} hPair
      exact ⟨c, hc a (by simp), hc b (by simp)⟩
    have hNonemptyP (i : I) : Nonempty (P i) := by
      have hEmpty : HasCardinalLT (∅ : Set (P i)) κ :=
        hasCardinalLT_of_finite _ _ hκ.aleph0_le
      obtain ⟨b, _⟩ := hPub i ∅ hEmpty
      exact ⟨b⟩
    let p0 (i : I) : P i := Classical.choice (hNonemptyP i)
    let pr (i : I) : ProdP → ULift.{max (u + 1) w} (P i) := fun q ↦ ULift.up (q.val i)
    have hprMono (i : I) : Monotone (pr i) := fun _ _ h ↦ h i
    have hprCof (i : I) : IsCofinal (nerveMap (hprMono i).functor) := by
      refine isCofinal_nerveMap_of_isDirected (hprMono i) fun b ↦ ?_
      refine ⟨⟨fun j ↦ if h : j = i then h ▸ b.down else p0 j⟩, ?_⟩
      change b.down ≤ (if h : i = i then h ▸ b.down else p0 i)
      simp
    let dProd : nerve ProdP ⟶ ∏ᶜ B :=
      Pi.lift fun i ↦ nerveMap (hprMono i).functor ≫ dP i
    let cProd : simplicialRightCone (nerve ProdP) ⟶ ∏ᶜ C :=
      Pi.lift fun i ↦ simplicialRightConeFunctor.map (nerveMap (hprMono i).functor) ≫ cP i
    refine ⟨nerve ProdP, small_nerve_of_smallAmbient, hProdFilt, dProd, cProd, ?_, ?_, ?_⟩
    · apply Pi.hom_ext
      intro i
      dsimp only [dProd, cProd]
      rw [Category.assoc, Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc,
        ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hcdP i,
        Category.assoc]
      rfl
    · refine (isColimitDiagram_pi_iff cProd).2 fun i ↦ ?_
      let : (C i).Quasicategory := hQ i
      rw [Pi.lift_comp_π]
      exact ((hprCof i).isColimitDiagram_reindex_iff (cP i)).2 (hcP i)
    · refine homotopyCategory_pi_iso_of_factors hQ fun i ↦ ?_
      have hProjApex :
          (Pi.π C i).app (op ⦋0⦌) (cProd.app (op ⦋0⦌) (simplicialRightConeVertex (nerve ProdP))) =
            (cP i).app (op ⦋0⦌) (simplicialRightConeVertex (nerve (ULift.{max (u + 1) w} (P i)))) := by
        have h1 : (Pi.π C i).app (op ⦋0⦌)
            (cProd.app (op ⦋0⦌) (simplicialRightConeVertex (nerve ProdP))) =
            (cProd ≫ Pi.π C i).app (op ⦋0⦌) (simplicialRightConeVertex (nerve ProdP)) := rfl
        rw [h1, Pi.lift_comp_π]
        have hp : simplicialRightConePoint.app (nerve ProdP) ≫
            simplicialRightConeFunctor.map (nerveMap (hprMono i).functor) =
            simplicialRightConePoint.app (nerve (ULift.{max (u + 1) w} (P i))) :=
          (simplicialJoinInr_naturality _ (𝟙 (Δ[0] : SSet.{max (u + 1) w}))).trans (Category.id_comp _)
        exact congrArg SSet.yonedaEquiv (by
          change (simplicialRightConePoint.app _ ≫
            simplicialRightConeFunctor.map (nerveMap (hprMono i).functor)) ≫ cP i = _
          rw [hp])
      rw [hProjApex]
      exact hIsoP i

/-- **HTT Lemma 5.4.7.2 (first clause), ambient universe.** A `u`-small product of accessible ∞-categories in
`SSet.{max (u + 1) w}` is accessible. -/
theorem isAccessibleQuasicategory_pi_ambient {I : Type (max (u + 1) w)} [Small.{u} I]
    {C : I → SSet.{max (u + 1) w}} (hAcc : ∀ i, IsAccessibleQuasicategory.{u, max (u + 1) w} (C i)) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} (∏ᶜ C) := by
  have hLoc (i : I) : IsLocallySmallQuasicategory.{u, max (u + 1) w} (C i) := (hAcc i).1
  choose κ hκAcc using fun i ↦ (hAcc i).2
  have hQ (i : I) : (C i).Quasicategory := (hκAcc i).1.quasicategory
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max (Cardinal.mk (Shrink.{u} I)) (⨆ i : I, κ i))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hIτ : HasCardinalLT I τ := by
    have h1 : HasCardinalLT (Shrink.{u} I) τ := by
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_trans (Cardinal.cantor μ) (Order.lt_succ _))
    exact (hasCardinalLT_iff_of_equiv (equivShrink.{u} I) τ).2 h1
  have hτAcc (i : I) : IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} (C i) τ := by
    have hκi : κ i ≤ μ :=
      le_trans (le_ciSup Cardinal.bddAbove_of_small i)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general.{u, max (u + 1) w}
      (hLoc i) (hκAcc i) hτ (hasSharpCardinalBound_succ_two_pow hκi hμ₀)
  exact ⟨isLocallySmallQuasicategory_pi hQ hLoc, ⟨τ, isKappaAccessibleQuasicategory_pi_ambient hτ hIτ hτAcc⟩⟩

end

end AccessibleProducts

end HigherToposTheory
