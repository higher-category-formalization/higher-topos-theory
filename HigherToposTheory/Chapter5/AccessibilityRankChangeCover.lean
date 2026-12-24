module

public import HigherToposTheory.Chapter5.AccessibilityRankChange
public import HigherToposTheory.Chapter5.DirectedPosetCoverColimits
public import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.CompactPresheaves
import all HigherToposTheory.Chapter5.SmallFilteredPosets
import HigherToposTheory.Chapter5.SmallPosetNerve
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import LeanFormalizations.Quasicategories.SmallFinalSubcomplexes
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter4.PointedSectionSpaces

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open HigherToposTheory.DiagramDecomposition HigherToposTheory.DirectedPosetCover
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private theorem isKappaFiltered_nerve_of_isCardinalFiltered
    (A : Type v) [PartialOrder A] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered A κ] :
    IsKappaFiltered (nerve A) κ := by
  apply (isKappaFiltered_nerve_iff Fact.out).2
  intro B hB
  exact ⟨IsCardinalFiltered.max (Subtype.val : B → A) hB,
    fun b hb ↦ leOfHom (IsCardinalFiltered.toMax (Subtype.val : B → A) hB ⟨b, hb⟩)⟩

private theorem small_nerve_of_small_poset (A : Type v) [PartialOrder A] [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve A) := by
  intro d
  apply small_of_injective (f := fun (x : (nerve A).obj d) (k : Fin (d.unop.len + 1)) ↦ x.obj k)
  intro x y h
  exact ComposableArrows.ext (congrFun h) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The actual inclusion poset of the sharp-rank exhaustion. -/
abbrev sharpRankCover (A : Type v) [PartialOrder A] (κ τ : Cardinal.{u}) [Fact κ.IsRegular] :
    SmallFilteredSubposet A κ τ →o Set A :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- A colimit on the original filtered poset is a colimit of its actual
coherent stage diagram. The comparison preserves the specified original cone. -/
theorem exists_sharpRankStageColimit {A : Type (u + 1)} [PartialOrder A] [Small.{u} A]
    {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    [IsCardinalFiltered A κ] (hsharp : HasSharpCardinalBound κ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (p : nerve A ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    let U := sharpRankCover A κ τ
    (FunctorToTypes.Small.{u} (nerve (SmallFilteredSubposet A κ τ))) ∧
    IsKappaFiltered (nerve (SmallFilteredSubposet A κ τ)) τ ∧
    ∃ (q : decompositionSSet (nerveStages U) ⟶ C)
      (hp : prefixInclusion (nerveStages U) ≫ q = p),
      (∀ j, IsKappaSmall (nerve (U j)) τ ∧ IsKappaFiltered (nerve (U j)) κ ∧
        IsColimitDiagram (coneMap (nerveStages U) j ≫ q)) ∧
      let r := prefixUndercategoryRestriction (nerveStages U) p q hp
      let s := nerveUndercategoryRestriction (nerveStages U) q
      r ≫ simplicialUndercategoryProjection p =
        s ≫ simplicialUndercategoryProjection (coherentStageDiagram U q) ∧
      ∃ d : (simplicialUndercategory q) _⦋0⦌,
        r.app (op ⦋0⦌) d = c ∧
          IsInfinityColimit (coherentStageDiagram U q) (s.app (op ⦋0⦌) d) := by
  let I := SmallFilteredSubposet A κ τ
  let U := sharpRankCover A κ τ
  let : IsCardinalFiltered I τ := isCardinalFiltered_smallFilteredSubposet hsharp
  let : CategoryTheory.IsFiltered I := isFiltered_of_isCardinalFiltered I τ
  let : IsDirectedOrder I :=
    ⟨fun i j ↦ ⟨IsFiltered.max i j, leOfHom (IsFiltered.leftToMax i j),
      leOfHom (IsFiltered.rightToMax i j)⟩⟩
  have hcover (a : A) : ∃ j, a ∈ U j := by
    have h : a ∈ ⋃ j : I, (U j) := by
      rw [show (⋃ j : I, (U j)) = Set.univ from iUnion_smallFilteredSubposet hsharp]
      exact Set.mem_univ _
    exact Set.mem_iUnion.1 h
  have hfilter (j : I) : IsKappaFiltered (nerve (U j)) κ := by
    let : IsCardinalFiltered (U j) κ := j.property.1
    exact isKappaFiltered_nerve_of_isCardinalFiltered _
  have hstage (j : I) : ∃ cI : simplicialRightCone (nerve (U j)) ⟶ C,
      simplicialRightConeDiagram.app (nerve (U j)) ≫ cI = nerveMap (inclusion U j) ≫ p ∧
      IsColimitDiagram cI := by
    let : Small.{u} (U j) := small_of_injective Subtype.val_injective
    let := small_nerve_of_small_poset.{u} (U j)
    exact hC (hfilter j) _
  choose cI hI hcI using hstage
  obtain ⟨q, hp, hq, _, _, hπ, d, hd, _, hd'⟩ :=
    exists_coherentStageColimitComparison U hcover p cI hI hcI c hc
  let : Small.{u} I := small_of_injective Subtype.val_injective
  refine ⟨small_nerve_of_small_poset I, isKappaFiltered_nerve_of_isCardinalFiltered I,
    q, hp, ?_, hπ, d, hd, hd'⟩
  intro j
  exact ⟨(hasCardinalLT_nonDegenerate_posetNerve_iff (Fact.out : τ.IsRegular).aleph0_le).2
    j.property.2, hfilter j, (hq j).symm ▸ hcI j⟩

private theorem apex_eq_projection {L C : SSet.{v}} {p : L ⟶ C}
    (z : (simplicialUndercategory p) _⦋0⦌) :
    simplicialRightConePoint.app L ≫ (simplicialUndercategoryVertexEquiv p z).val =
      SSet.yonedaEquiv.symm z ≫ simplicialUndercategoryProjection p := by
  rw [simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryVertexEquiv_apply_val]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reassemble the original small filtered colimit as a small larger-rank
filtered colimit. The stage vertices are the apices of the actual restricted
diagrams in the old generators. -/
theorem exists_sharpRankStagePresentation {G C K : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] {κ τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hsharp : HasSharpCardinalBound κ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hK : IsKappaFiltered K κ) (i : G ⟶ C) (p : K ⟶ G)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ i) :
    ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram d ∧
      simplicialRightConePoint.app J ≫ d = simplicialRightConePoint.app K ≫ c ∧
      ∀ x : J _⦋0⦌, ∃ (L : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} L)
        (f : L ⟶ G) (b : simplicialRightCone L ⟶ C),
        IsKappaSmall L τ ∧ IsKappaFiltered L κ ∧ IsColimitDiagram b ∧
        simplicialRightConeDiagram.app L ≫ b = f ≫ i ∧
        simplicialRightConePoint.app L ≫ b = SSet.const x ≫ simplicialRightConeDiagram.app J ≫ d := by
  let : Fact κ.IsRegular := ⟨hK.2.1⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨A, _, _, f, hA, hf⟩ := exists_small_cofinal_filteredPoset hK
  let : IsCardinalFiltered A κ := isCardinalFiltered_of_upperBounds (fun g hg ↦ by
    obtain ⟨b, hb⟩ := (isKappaFiltered_nerve_iff hK.2.1).1 hA (Set.range g)
      (hg.of_surjective _ Set.rangeFactorization_surjective)
    exact ⟨b, fun t ↦ hb (g t) ⟨t, rfl⟩⟩)
  let pA := f ≫ p ≫ i
  let cA := simplicialRightConeFunctor.map f ≫ c
  have hcA := (hf.isColimitDiagram_reindex_iff c).2 hc
  have hbaseA : simplicialRightConeDiagram.app (nerve A) ≫ cA = pA := by
    dsimp only [cA, pA]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality f, Category.assoc, hbase, Functor.id_map]
  let zA := (simplicialUndercategoryVertexEquiv pA).symm ⟨cA, hbaseA⟩
  have heA : (simplicialUndercategoryVertexEquiv pA zA).val = cA :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv pA).apply_symm_apply ⟨cA, hbaseA⟩)
  have hzA : IsInfinityColimit pA zA := (isInfinityColimit_iff_isColimitDiagram _ _).2 (heA ▸ hcA)
  obtain ⟨hsmall, hF, q, hp, hstages, hπ, z, hz, hcol⟩ :=
    exists_sharpRankStageColimit hsharp hC pA zA hzA
  let U := sharpRankCover A κ τ
  let g := coherentStageDiagram U q
  let zJ := (nerveUndercategoryRestriction (nerveStages U) q).app (op ⦋0⦌) z
  let d := (simplicialUndercategoryVertexEquiv g zJ).val
  have hd : simplicialRightConeDiagram.app _ ≫ d = g :=
    (simplicialUndercategoryVertexEquiv g zJ).property
  refine ⟨_, hsmall, d, hF, (isInfinityColimit_iff_isColimitDiagram _ _).1 hcol, ?_, ?_⟩
  · have hzP : (SSet.yonedaEquiv.symm z : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        prefixUndercategoryRestriction (nerveStages U) pA q hp = SSet.yonedaEquiv.symm zA := by
      rw [SSet.yonedaEquiv_symm_comp, hz]
    have hzN : (SSet.yonedaEquiv.symm z : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        nerveUndercategoryRestriction (nerveStages U) q = SSet.yonedaEquiv.symm zJ :=
      SSet.yonedaEquiv_symm_comp _ _
    have h := congrArg ((SSet.yonedaEquiv.symm z : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ ·) hπ
    rw [← Category.assoc, ← Category.assoc, hzP, hzN] at h
    calc
      _ = SSet.yonedaEquiv.symm zJ ≫ simplicialUndercategoryProjection g := apex_eq_projection zJ
      _ = SSet.yonedaEquiv.symm zA ≫ simplicialUndercategoryProjection pA := h.symm
      _ = simplicialRightConePoint.app (nerve A) ≫ cA := by
        rw [← apex_eq_projection zA, heA]
      _ = _ := by
        dsimp only [cA]
        rw [← Category.assoc, ← simplicialRightConePoint.naturality f]
        rfl
  · intro x
    let j := CategoryTheory.nerveEquiv x
    have hj : ComposableArrows.mk₀ j = x := Equiv.symm_apply_apply CategoryTheory.nerveEquiv x
    let b := coneMap (nerveStages U) j ≫ q
    have hsmallj : Small.{u} (U j) := small_of_injective Subtype.val_injective
    refine ⟨_, small_nerve_of_small_poset (U j), nerveMap (inclusion U j) ≫ f ≫ p, b,
      (hstages j).1, (hstages j).2.1, (hstages j).2.2, ?_, ?_⟩
    · change simplicialRightConeDiagram.app ((nerveStages U).obj j).left ≫
        (coneMap (nerveStages U) j ≫ q) = _
      rw [← Category.assoc, simplicialRightConeDiagram_coneMap, Category.assoc, hp]
      simp only [pA, Category.assoc]
      rfl
    · refine Eq.trans ?_ (congrArg (SSet.const x ≫ ·) hd).symm
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact ((congrArg (g.app (op ⦋0⦌)) hj).symm.trans (coherentStageDiagram_vertex U q j)).symm

/-- The compactness of every stage follows from the actual colimit of its
original diagram. -/
theorem CompactStageColimits.isSmallKappaCompact_apex {G C : SSet.{u + 1}} [C.Quasicategory]
    {i : G ⟶ C} {κ τ : Cardinal.{u}} (a : CompactStageColimits i κ τ)
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hle : κ ≤ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hi : ∀ x : G _⦋0⦌, IsSmallKappaCompact.{u + 1, u, u} (SSet.const x ≫ i) κ)
    (s : CompactStageDiagram G κ τ) :
    IsSmallKappaCompact.{u + 1, u, u} (SSet.const (a.apex s)) τ := by
  have hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C τ :=
    fun hL d ↦ hC (hL.of_le hκ hle) d
  have ht : (SSet.const (a.apex s) : Δ[0] ⟶ C) = simplicialRightConePoint.app _ ≫ a.cone s := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [ht]
  apply isSmallKappaCompact_colimitConePoint hτ hCτ s.property.1 _ (a.isColimit s)
  intro x
  rw [a.base s, ← Category.assoc, SSet.const_comp]
  exact fun hL c hc ↦ hi _ (hL.of_le hκ hle) c hc

open MonoidalCategory MonoidalClosed in
/-- In the original presheaf model, fixing the vertices fixes the objects
of every enriched simplex label. The remaining maps have the universe of
the Kan-complex homs. The argument applies to any actual subcomplex. -/
theorem hasSmallFixedVertexSimplices_of_monoToPresheaves {O C : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} O] (j : C ⟶ (ihom O).obj spaces.{u}) [Mono j] :
    HasSmallFixedVertexSimplices C := by
  rintro ⟨d⟩ vertices
  induction d using SimplexCategory.rec with
  | _ n =>
    let T := (Δ[n] : SSet.{u + 1})
    let Q := {x : C _⦋n⦌ // ∀ f : ⦋0⦌ ⟶ ⦋n⦌, C.map f.op x = vertices f}
    let : FunctorToTypes.Small.{u} (O ⊗ T) := small_tensor_stdSimplex O n
    let v : (O ⊗ T) _⦋0⦌ → spaces.{u} _⦋0⦌ := fun ⟨o, t⟩ ↦
      (evalAtVertex o spaces.{u}).app (op ⦋0⦌) (j.app (op ⦋0⦌) (vertices (stdSimplex.objEquiv t)))
    let := small_maps_to_spaces_fixed_vertices v
    let encode (x : Q) : {f : O ⊗ T ⟶ spaces.{u} //
        ∀ z : (O ⊗ T) _⦋0⦌, f.app (op ⦋0⦌) z = v z} :=
      ⟨uncurry (SSet.yonedaEquiv.symm x.val ≫ j), fun ⟨o, t⟩ ↦ by
        rw [uncurry_app_vertex]
        change (evalAtVertex o spaces.{u}).app (op ⦋0⦌)
          (j.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm x.val).app (op ⦋0⦌) t)) = _
        rw [SSet.yonedaEquiv_symm_app, x.property]⟩
    apply small_of_injective (f := encode)
    intro x y h
    apply Subtype.ext
    apply SSet.yonedaEquiv.symm.injective
    exact (cancel_mono j).1 (uncurry_injective (congrArg Subtype.val h))

/-- Larger-rank generation on the original category. The bound on the
indexing shape stays at the mapping universe and the new cone has
the original apex map. -/
theorem exists_sharpRankCompactPresentation {G C K : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] {κ τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hsharp : HasSharpCardinalBound κ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hK : IsKappaFiltered K κ) (i : G ⟶ C)
    (hi : ∀ x : G _⦋0⦌, IsSmallKappaCompact.{u + 1, u, u} (SSet.const x ≫ i) κ)
    (p : K ⟶ G) (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ i) :
    let Q := smallKappaCompactObjects.{u + 1, u, u} C τ
    ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ (Q : SSet.{u + 1})) (e : simplicialRightCone J ⟶ C),
      IsKappaFiltered J τ ∧ IsColimitDiagram e ∧
      simplicialRightConeDiagram.app J ≫ e = d ≫ Q.ι ∧
      simplicialRightConePoint.app J ≫ e = simplicialRightConePoint.app K ≫ c ∧
      ∀ x : J _⦋0⦌, ∃ (L : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} L)
        (f : L ⟶ G) (b : simplicialRightCone L ⟶ C),
        IsKappaSmall L τ ∧ IsKappaFiltered L κ ∧ IsColimitDiagram b ∧
        simplicialRightConeDiagram.app L ≫ b = f ≫ i ∧
        simplicialRightConePoint.app L ≫ b = SSet.const x ≫ simplicialRightConeDiagram.app J ≫ e := by
  obtain ⟨J, hJ, e, hF, he, htip, hstages⟩ := exists_sharpRankStagePresentation hτ hsharp hC hK i p c hc hbase
  let : Fact τ.IsRegular := ⟨hτ⟩
  have hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C τ :=
    fun hL f ↦ hC (hL.of_le hK.2.1 hsharp.le) f
  let Q := smallKappaCompactObjects.{u + 1, u, u} C τ
  have hvertices (x : J _⦋0⦌) :
      IsSmallKappaCompact.{u + 1, u, u} (SSet.const x ≫ simplicialRightConeDiagram.app J ≫ e) τ := by
    obtain ⟨L, hLsmall, f, b, hL, _, hb, hbBase, hbTip⟩ := hstages x
    rw [← hbTip]
    apply isSmallKappaCompact_colimitConePoint hτ hCτ hL b hb
    intro y
    rw [hbBase, ← Category.assoc, SSet.const_comp]
    exact fun h diagram hcol ↦ hi _ (h.of_le hK.2.1 hsharp.le) diagram hcol
  let d := simplicialRightConeDiagram.app J ≫ e
  have hrange : Subcomplex.range d ≤ Q := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change IsSmallKappaCompact.{u + 1, u, u} (SSet.const (d.app (op ⦋0⦌) x)) τ
    rw [← SSet.const_comp]
    exact hvertices x
  exact ⟨J, hJ, Subcomplex.lift d hrange, e, hF, he, (Subcomplex.lift_ι _ _).symm, htip, hstages⟩

/-- If the original apex is compact at the new rank, its identity factors
through an actual leg of the coherent larger-rank colimit. Its chosen
stage representative is indexed by an actual old-generator diagram. -/
theorem CompactStageColimits.exists_retract_apex {G C K : SSet.{u + 1}} [C.Quasicategory]
    [FunctorToTypes.Small.{u} K] {κ τ : Cardinal.{u}} {i : G ⟶ C}
    (a : CompactStageColimits i κ τ) (hτ : τ.IsRegular) (hsharp : HasSharpCardinalBound κ τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u}
      C κ) (hK : IsKappaFiltered K κ)
    (p : K ⟶ G) (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ i)
    (hcompact : IsSmallKappaCompact.{u + 1, u, u}
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))) τ) :
    ∃ s : CompactStageDiagram G κ τ,
      Nonempty (Retract (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)))
        (SSet.HomotopyCategory.mk (a.apex s))) := by
  obtain ⟨J, _, e, hF, he, htip, hstages⟩ := exists_sharpRankStagePresentation hτ hsharp hC hK i p c hc hbase
  have hcompact' : IsSmallKappaCompact.{u + 1, u, u}
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ e))) τ := htip.symm ▸ hcompact
  obtain ⟨x, f, hf⟩ := exists_factor_identity_of_isSmallKappaCompact hF e he hcompact'
  obtain ⟨L, _, g, b, hL, hLκ, hb, hbBase, hbTip⟩ := hstages x
  obtain ⟨s, ⟨hs⟩⟩ := a.exists_iso_apex hτ hL hLκ g b hbBase hb
  have hx : SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ b) =
      (simplicialRightConeDiagram.app J ≫ e).app (op ⦋0⦌) x := by
    rw [hbTip, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  let r : Retract _ _ := ⟨SSet.HomotopyCategory.homMk f,
    SSet.HomotopyCategory.homMk (rightConeLegEdge e x), hf⟩
  refine ⟨s, ?_⟩
  rw [← htip]
  exact ⟨r.trans ((eqToIso (congrArg SSet.HomotopyCategory.mk hx.symm)) ≪≫ hs.symm).retract⟩

/-- Essential smallness of the full larger-rank compact subcategory from
a small family of old compact generators in a presheaf-size model.
The representatives are chosen splittings of endomorphisms of actual
compact stage apices. -/
theorem exists_small_model_smallKappaCompactObjects_of_sharpRank
    {G C : SSet.{u + 1}} [C.Quasicategory] [FunctorToTypes.Small.{u} G]
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hsharp : HasSharpCardinalBound κ τ)
    (hsmall : HasSmallFixedVertexSimplices C)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (i : G ⟶ C)
    (hi : ∀ x : G _⦋0⦌, IsSmallKappaCompact.{u + 1, u, u} (SSet.const x ≫ i) κ)
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (p : K ⟶ G) (c : simplicialRightCone K ⟶ C),
      IsKappaFiltered K κ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app K ≫ c = p ≫ i ∧
      simplicialRightConePoint.app K ≫ c = SSet.const x) :
    let Q := smallKappaCompactObjects.{u + 1, u, u} C τ
    ∃ (B : SSet.{u}) (f : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ (Q : SSet.{u + 1})),
      ((SSet.uliftFunctor.{u + 1, u}).obj B).Quasicategory ∧ categoricalEquivalences f := by
  let P : ObjectProperty C.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{u + 1, u, u} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ
  let Q := fullSubcategory C P
  let a := CompactStageColimits.ofHasColimits i hC (τ := τ)
  let A (s : CompactStageDiagram G κ τ) := SSet.HomotopyCategory.mk (a.apex s)
  obtain ⟨T, _, r, hr, hr'⟩ := exists_small_retraction_representatives.{u} A
    (fun s ↦ small_homotopyCategory_hom_of_smallFixedVertexSimplices hsmall (A s) (A s))
  let : Fact τ.IsRegular := ⟨hτ⟩
  have hP (t : T) : P (r t) := by
    obtain ⟨s, ⟨e⟩⟩ := hr t
    exact isSmallKappaCompact_of_retract e (a.isSmallKappaCompact_apex hκ hτ hsharp.le hC hi s)
  let q (t : T) : (Q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.HomotopyCategory.objEquiv (r t), (mem_fullSubcategory_obj_zero P _).2 (hP t)⟩
  apply exists_small_model_of_representatives (hsmall.of_mono Q.ι)
    (fun t ↦ SSet.HomotopyCategory.mk (q t))
  intro z
  let x := SSet.HomotopyCategory.objEquiv z
  obtain ⟨K, _, p, c, hK, hc, hbase, htip⟩ := hgen x.val
  have hx : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = x.val := by
    rw [htip, SSet.yonedaEquiv_const]
  have hcompact : IsSmallKappaCompact.{u + 1, u, u} (SSet.const x.val) τ :=
    (mem_fullSubcategory_obj_zero P x.val).1 x.property
  obtain ⟨s, hs⟩ := a.exists_retract_apex hτ hsharp hC hK p c hc hbase (hx.symm ▸ hcompact)
  rw [hx] at hs
  obtain ⟨t, ⟨e⟩⟩ := hr' _ s hs
  exact ⟨t, nonempty_iso_fullSubcategory_of_iso P (q t) x e⟩

end

end HigherToposTheory
