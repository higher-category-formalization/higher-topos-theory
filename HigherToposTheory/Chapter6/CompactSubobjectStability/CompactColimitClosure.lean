module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.CompactObjectRetracts
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter2.RelativeCones
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Closure of κ-compact objects under κ-small colimits

Basic monotonicity, cardinal-universe invariance, and isomorphism invariance of
`IsKappaCompactObject`, together with
[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(April 9, 2017, printed p. 401): in an ∞-category admitting small `κ`-filtered colimits,
the apex of any `κ`-small colimit diagram of `κ`-compact objects is `κ`-compact.

The proof uses HTT Proposition 5.1.3.2 (`isLimitDiagram_printedYoneda`) and HTT Proposition
5.3.3.3 (`IsKappaFiltered.isLimitDiagram_spaceColimitFunctor`) to compare the corepresented
diagram on a `κ`-filtered colimit cone with its chosen space-colimit replacement, deducing
homotopy equivalence of the apexes via `LimitConeMorphisms` and `PointwiseIsomorphisms`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w v'

namespace HigherToposTheory

open FunctorFilteredColimits

noncomputable section

/-! ### Monotonicity, cardinal-universe lift, and isomorphism invariance -/

/-- Enlarging the regular cardinal preserves existence of small filtered colimits. -/
theorem HasSmallKappaFilteredColimits.of_le {C : SSet.{u}} {κ τ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    HasSmallKappaFilteredColimits.{u, v, w} C τ where
  quasicategory := hC.quasicategory
  isRegular := hτ
  exists_colimit hK p := hC.exists_colimit (hK.of_le hC.isRegular h) p

/-- A `κ`-compact object is `τ`-compact for every regular cardinal `τ ≥ κ`. -/
theorem IsKappaCompactObject.of_le {C : SSet.{u}} {κ τ : Cardinal.{v}} {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} κ x) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsKappaCompactObject.{u, v, w} τ x where
  left := hx.1.of_le hτ h
  right hK c hc := hx.2 (hK.of_le hx.1.isRegular h) c hc

/-- Compactness is invariant under equivalence in the homotopy category. -/
theorem IsKappaCompactObject.of_iso {C : SSet.{u}} {κ : Cardinal.{v}} {x y : C _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)
    (hx : IsKappaCompactObject.{u, v, w} κ x) :
    IsKappaCompactObject.{u, v, w} κ y :=
  IsKappaCompactObject.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hx

/-- Lifting the universe of the regular cardinal does not change existence of
small `κ`-filtered colimits. -/
theorem hasSmallKappaFilteredColimits_lift_iff {C : SSet.{u}} {κ : Cardinal.{v}} :
    HasSmallKappaFilteredColimits.{u, max v v', w} C (Cardinal.lift.{v'} κ) ↔
      HasSmallKappaFilteredColimits.{u, v, w} C κ := by
  constructor
  · intro h
    refine ⟨h.quasicategory, (Cardinal.isRegular_lift_iff.{v', v}).1 h.isRegular,
      fun hK p ↦ h.exists_colimit ((isKappaFiltered_lift_iff _ _).2 hK) p⟩
  · intro h
    refine ⟨h.quasicategory, h.isRegular.lift,
      fun hK p ↦ h.exists_colimit ((isKappaFiltered_lift_iff _ _).1 hK) p⟩

/-- Lifting the universe of the regular cardinal does not change `κ`-compactness. -/
theorem isKappaCompactObject_lift_iff {C : SSet.{u}} {κ : Cardinal.{v}} {x : C _⦋0⦌} :
    IsKappaCompactObject.{u, max v v', w} (Cardinal.lift.{v'} κ) x ↔
      IsKappaCompactObject.{u, v, w} κ x := by
  constructor
  · intro h
    refine ⟨hasSmallKappaFilteredColimits_lift_iff.1 h.1, fun hK c hc ↦
      h.2 ((isKappaFiltered_lift_iff _ _).2 hK) c hc⟩
  · intro h
    refine ⟨hasSmallKappaFilteredColimits_lift_iff.2 h.1, fun hK c hc ↦
      h.2 ((isKappaFiltered_lift_iff _ _).1 hK) c hc⟩

/-! ### Uniqueness of limit and colimit cones up to homotopy -/

section ConeHomotopy

set_option backward.isDefEq.respectTransparency false in
private theorem diagramCylinderEdge_eval {B C : SSet.{u}} {f g : B ⟶ C}
    (F : B ⊗ Δ[1] ⟶ C) (h₀ : SSet.ι₀ ≫ F = f) (h₁ : SSet.ι₁ ≫ F = g) (a : B _⦋0⦌) :
    ((diagramCylinderEdge F h₀ h₁).map (PointwiseIsomorphisms.evaluation B C a)).edge =
      SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ F) := by
  change (PointwiseIsomorphisms.evaluation B C a).app (op ⦋1⦌) (SSet.yonedaEquiv (curry F)) = _
  rw [← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  unfold PointwiseIsomorphisms.evaluation
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
  have h1 : lift (SSet.const a) (curry F) =
      lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ (B ◁ curry F) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, Category.assoc, ← uncurry_eq, uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_diagramCylinderHom_of_pointwise {B C : SSet.{u}} [C.Quasicategory]
    {f g : B ⟶ C} (F : B ⊗ Δ[1] ⟶ C) (h₀ : SSet.ι₀ ≫ F = f) (h₁ : SSet.ι₁ ≫ F = g)
    (hpt : ∀ a : B _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ F))))) :
    IsIso (diagramCylinderHom F h₀ h₁) := by
  rw [diagramCylinderHom, PointwiseIsomorphisms.isIso_homMk_iff]
  intro a
  have he : ((diagramCylinderEdge F h₀ h₁).map (PointwiseIsomorphisms.evaluation B C a)).edge =
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ F))).edge :=
    diagramCylinderEdge_eval F h₀ h₁ a
  have := hpt a
  set e₁ := (diagramCylinderEdge F h₀ h₁).map (PointwiseIsomorphisms.evaluation B C a)
  set e₂ := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ F))
  have hs := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
  have ht := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
  rw [homMk_eq_of_edge_eq hs ht e₁ e₂ he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_homMk_edge_of_eq {C : SSet.{u}} [C.Quasicategory]
    {e₁ : (Δ[1] : SSet.{u}) ⟶ C} {x y : C _⦋0⦌} (e₂ : C.Edge x y)
    (h : SSet.yonedaEquiv e₁ = e₂.edge) [IsIso (SSet.HomotopyCategory.homMk e₂)] :
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e₁))) := by
  set a := Edge.mk' (SSet.yonedaEquiv e₁)
  have he : a.edge = e₂.edge := h
  have hs := a.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
  have ht := a.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
  rw [homMk_eq_of_edge_eq hs ht a e₂ he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_homMk_constEdge {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (he : e = SSet.const x) :
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) := by
  subst he
  have h1 : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) = (Edge.id x).edge := by
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ (0 : Fin 1)).op x
    rw [hσ]
  let : IsIso (SSet.HomotopyCategory.homMk (Edge.id x)) := by
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  exact isIso_homMk_edge_of_eq (Edge.id x) h1

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_fatCones_of_iso {K X : SSet.{u}} [X.Quasicategory]
    {b : K ⟶ X} (q₀ q₁ : fatJoin (Δ[0] : SSet.{u}) K ⟶ X)
    (h₀ : fatJoinInr Δ[0] K ≫ q₀ = b) (h₁ : fatJoinInr Δ[0] K ≫ q₁ = b)
    (iso_st : SSet.HomotopyCategory.mk (SSet.yonedaEquiv (fatConePoint q₀ h₀)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (fatConePoint q₁ h₁))) :
    AreHomotopic q₀ q₁ := by
  let s := fatConePoint q₀ h₀
  let t := fatConePoint q₁ h₁
  let : (fatOvercategory b).Quasicategory := quasicategory_fatOvercategory b
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso_st.hom
  have heIso : IsIso (SSet.HomotopyCategory.homMk e) := he.symm ▸ inferInstanceAs (IsIso iso_st.hom)
  let m : (Δ[1] : SSet.{u}) ⟶ fatOvercategory b := SSet.yonedaEquiv.symm e.edge
  let R : fatJoin (Δ[1] : SSet.{u}) K ⟶ X := (fatOvercategoryHomEquiv b Δ[1] m).val
  let H : fatJoin (Δ[0] : SSet.{u}) K ⊗ Δ[1] ⟶ X := fixedBasePrism K ≫ R
  have hR : fatJoinInr Δ[1] K ≫ R = b := (fatOvercategoryHomEquiv b Δ[1] m).property
  have hH₀ : SSet.ι₀ ≫ H = q₀ := by
    have hm : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ m = s := by
      rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      exact Equiv.symm_apply_apply SSet.yonedaEquiv s
    change cylinderEnd _ 0 ≫ fixedBasePrism K ≫ R = q₀
    rw [← Category.assoc, fixedBasePrism_end]
    change fatJoin.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 K) ≫
      (fatOvercategoryHomEquiv b _ m).val = _
    rw [← fatOvercategoryHomEquiv_naturality, hm, fatConePoint_val]
  have hH₁ : SSet.ι₁ ≫ H = q₁ := by
    have hm : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ m = t := by
      rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      exact Equiv.symm_apply_apply SSet.yonedaEquiv t
    change cylinderEnd _ 1 ≫ fixedBasePrism K ≫ R = q₁
    rw [← Category.assoc, fixedBasePrism_end]
    change fatJoin.map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 K) ≫
      (fatOvercategoryHomEquiv b _ m).val = _
    rw [← fatOvercategoryHomEquiv_naturality, hm, fatConePoint_val]
  have hIso : IsIso (diagramCylinderHom H hH₀ hH₁) := by
    apply isIso_diagramCylinderHom_of_pointwise H hH₀ hH₁
    intro a
    rcases fatJoin.vertex_cases a with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · have hEdge : lift (SSet.const ((fatJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x))
          (𝟙 (Δ[1] : SSet.{u})) ≫ H = m ≫ fatOvercategoryProjection b := by
        have hlift : lift (SSet.const ((fatJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x))
            (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ (fatJoinInl Δ[0] K ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        rw [hlift, Category.assoc, show H = fixedBasePrism K ≫ R from rfl, fixedBasePrism,
          ← Category.assoc (fatJoinInl Δ[0] K ▷ Δ[1]),
          fatJoinTensorComparison_inl_assoc, fatJoin.inl_map, Category.assoc]
        have hl : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ snd Δ[0] Δ[1] = 𝟙 _ := by simp
        rw [← Category.assoc, hl, Category.id_comp]
        exact (fatOvercategoryProjection_homEquiv b m).symm
      rw [hEdge]
      let : IsIso (SSet.HomotopyCategory.homMk (e.map (fatOvercategoryProjection b))) := by
        change IsIso ((SSet.mapHomotopyCategory (fatOvercategoryProjection b)).map
          (SSet.HomotopyCategory.homMk e))
        infer_instance
      exact isIso_homMk_edge_of_eq (e.map (fatOvercategoryProjection b)) (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
    · have hEdge : lift (SSet.const ((fatJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) k))
          (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.const (b.app (op ⦋0⦌) k) := by
        have hlift : lift (SSet.const ((fatJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) k))
            (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ (fatJoinInr Δ[0] K ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        rw [hlift, Category.assoc, show H = fixedBasePrism K ≫ R from rfl,
          fixedBasePrism_base_assoc, hR, lift_fst_assoc, SSet.const_comp]
      exact isIso_homMk_constEdge hEdge
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  exact Quotient.sound ⟨asIso (diagramCylinderHom H hH₀ hH₁)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_fatCones_same_base {K X : SSet.{u}} [X.Quasicategory]
    {b : K ⟶ X} (q₀ q₁ : fatJoin (Δ[0] : SSet.{u}) K ⟶ X)
    (h₀ : fatJoinInr Δ[0] K ≫ q₀ = b) (h₁ : fatJoinInr Δ[0] K ≫ q₁ = b)
    (hq₀ : SimplicialMap.IsHFinal (SSet.yonedaEquiv (fatConePoint q₀ h₀)))
    (hq₁ : SimplicialMap.IsHFinal (SSet.yonedaEquiv (fatConePoint q₁ h₁))) :
    AreHomotopic q₀ q₁ := by
  let : (fatOvercategory b).Quasicategory := quasicategory_fatOvercategory b
  obtain ⟨hs_fin⟩ := hq₀.isTerminal_homotopyCategory
  obtain ⟨ht_fin⟩ := hq₁.isTerminal_homotopyCategory
  exact areHomotopic_fatCones_of_iso q₀ q₁ h₀ h₁ (hs_fin.uniqueUpToIso ht_fin)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_compareCone {K X : SSet.{u}} [X.Quasicategory]
    {q₀ q₁ : simplicialLeftCone K ⟶ X}
    (h : AreHomotopic (compareCone K ≫ q₀) (compareCone K ≫ q₁)) :
    AreHomotopic q₀ q₁ := by
  let j := compareCone K
  have hce : SimplicialMap.IsCategoricalEquivalence ((pre j).app X) :=
    (isCategoricalEquivalence_fatJoinComparison Δ[0] K).functorSimplicialSet_precomp X
  let P := SSet.mapHomotopyCategory ((pre j).app X)
  let : P.IsEquivalence := hce.isEquivalence_mapHomotopyCategory
  obtain ⟨iso1⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let iso2 : P.obj (diagramHomotopyObject q₀) ≅ P.obj (diagramHomotopyObject q₁) :=
    eqToIso (diagramHomotopyObject_restriction j q₀) ≪≫ iso1 ≪≫
      (eqToIso (diagramHomotopyObject_restriction j q₁)).symm
  exact (areHomotopic_iff_functionSpaceIsoClass_eq q₀ q₁).2
    (Quotient.sound ⟨P.preimageIso iso2⟩)

private theorem fatConePoint_isHFinal_of_eq {K X : SSet.{u}} [X.Quasicategory]
    {b : K ⟶ X} (q : simplicialLeftCone K ⟶ X) (hq : IsLimitDiagram q)
    (hb : simplicialLeftConeDiagram.app K ≫ q = b)
    (hfat : fatJoinInr Δ[0] K ≫ (compareCone K ≫ q) = b) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (fatConePoint (compareCone K ≫ q) hfat)) := by
  subst hb
  exact fatConePoint_isHFinal q hq

set_option backward.isDefEq.respectTransparency false in
/-- Two limit diagrams in a quasicategory with homotopic base diagrams are homotopic. -/
theorem areHomotopic_of_isLimitDiagram_of_areHomotopic_base {K X : SSet.{u}} [X.Quasicategory]
    {q₀ q₁ : simplicialLeftCone K ⟶ X} (hq₀ : IsLimitDiagram q₀) (hq₁ : IsLimitDiagram q₁)
    (hbase : AreHomotopic (simplicialLeftConeDiagram.app K ≫ q₀)
      (simplicialLeftConeDiagram.app K ≫ q₁)) :
    AreHomotopic q₀ q₁ := by
  let b₀ : K ⟶ X := simplicialLeftConeDiagram.app K ≫ q₀
  let b₁ : K ⟶ X := simplicialLeftConeDiagram.app K ≫ q₁
  let j := compareCone K
  obtain ⟨isoB⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq b₀ b₁).1 hbase)
  obtain ⟨eB, heB⟩ := exists_edge_of_homotopyCategory_hom isoB.hom
  have heBIso : IsIso (SSet.HomotopyCategory.homMk eB) :=
    heB.symm ▸ inferInstanceAs (IsIso isoB.hom)
  let F : K ⊗ Δ[1] ⟶ X := uncurry (SSet.yonedaEquiv.symm eB.edge)
  obtain ⟨hF₀, hF₁⟩ := cylinder_uncurry_edge_endpoints eB
  let c₀ := j ≫ q₀
  let c₁ := j ≫ q₁
  have hc₀b : fatJoinInr Δ[0] K ≫ c₀ = b₀ := by rw [← Category.assoc, fatJoinInr_comparison]; rfl
  have hc₁b : fatJoinInr Δ[0] K ≫ c₁ = b₁ := by rw [← Category.assoc, fatJoinInr_comparison]; rfl
  -- Lift the cylinder `F` to `fatCone K` with fixed apex `c₀(-∞)`.
  let a := fatJoinInl (Δ[0] : SSet.{u}) K ≫ c₀
  let p := fatUndercategoryProjection a
  let s₀ := (fatUndercategoryHomEquiv a K).symm ⟨c₀, rfl⟩
  have hs : (fatUndercategoryHomEquiv a K s₀).val = c₀ :=
    congrArg Subtype.val (Equiv.apply_symm_apply (fatUndercategoryHomEquiv a K) ⟨c₀, rfl⟩)
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection a)
  have sq : CommSq s₀ SSet.ι₀ p F := ⟨by
    rw [hF₀, ← hc₀b, fatUndercategoryProjection_homEquiv, hs]⟩
  obtain ⟨r⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint K p hp).sq_hasLift sq).exists_lift
  let R := (fatUndercategoryHomEquiv a (K ⊗ Δ[1]) r.l).val
  let H : fatJoin (Δ[0] : SSet.{u}) K ⊗ Δ[1] ⟶ X := fixedApexPrism K ≫ R
  have hHbase : (fatJoinInr Δ[0] K ▷ Δ[1]) ≫ H = F := by
    change (fatConeBase K ▷ Δ[1]) ≫ fixedApexPrism K ≫ R = F
    rw [fixedApexPrism_base_assoc]
    exact (fatUndercategoryProjection_homEquiv a r.l).symm.trans r.fac_right
  have hH₀ : SSet.ι₀ ≫ H = c₀ := by
    change cylinderEnd (fatCone K) 0 ≫ fixedApexPrism K ≫ R = c₀
    rw [← Category.assoc, fixedApexPrism_end]
    change fatJoin.map (𝟙 _) SSet.ι₀ ≫ (fatUndercategoryHomEquiv a _ r.l).val = _
    rw [← fatUndercategoryHomEquiv_naturality, r.fac_left, hs]
  let c₀' := SSet.ι₁ ≫ H
  have hc₀'b : fatJoinInr Δ[0] K ≫ c₀' = b₁ := by
    dsimp only [c₀']
    rw [← Category.assoc, show SSet.ι₁ = cylinderEnd (fatCone K) 1 from rfl,
      ← cylinderEnd_natural (fatJoinInr Δ[0] K) 1, Category.assoc, hHbase]
    exact hF₁
  have hHIso : IsIso (diagramCylinderHom H hH₀ rfl) := by
    apply isIso_diagramCylinderHom_of_pointwise H hH₀ rfl
    intro v
    rcases fatJoin.vertex_cases v with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · have hEdge : lift (SSet.const ((fatJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x))
          (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.const (a.app (op ⦋0⦌) x) := by
        have hlift : lift (SSet.const ((fatJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x))
            (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ (fatJoinInl Δ[0] K ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        rw [hlift, Category.assoc, show H = fixedApexPrism K ≫ R from rfl, fixedApexPrism,
          ← Category.assoc (fatJoinInl Δ[0] K ▷ Δ[1]),
          fatJoinTensorComparison_inl_assoc, fatJoin.inl_map, Category.assoc,
          (fatUndercategoryHomEquiv a _ r.l).property, lift_fst_assoc, SSet.const_comp]
      exact isIso_homMk_constEdge hEdge
    · have hEdge : lift (SSet.const ((fatJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) k))
          (𝟙 (Δ[1] : SSet.{u})) ≫ H = lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ F := by
        have hlift : lift (SSet.const ((fatJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) k))
            (𝟙 (Δ[1] : SSet.{u})) =
            lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ (fatJoinInr Δ[0] K ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        rw [hlift, Category.assoc, hHbase]
      rw [hEdge]
      have hEv := ((PointwiseIsomorphisms.isIso_homMk_iff eB).1 heBIso) k
      have hEq : ((eB.map (PointwiseIsomorphisms.evaluation K X k)).edge) =
          SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ F) := by
        have h1 := diagramCylinderEdge_eval F hF₀ hF₁ k
        have h2 : (diagramCylinderEdge F hF₀ hF₁).edge = eB.edge := by
          change SSet.yonedaEquiv (curry (uncurry (SSet.yonedaEquiv.symm eB.edge))) = eB.edge
          rw [curry_uncurry, Equiv.apply_symm_apply]
        have h3 : (diagramCylinderEdge F hF₀ hF₁).map (PointwiseIsomorphisms.evaluation K X k) =
            eB.map (PointwiseIsomorphisms.evaluation K X k) := by
          apply Edge.ext
          change (PointwiseIsomorphisms.evaluation K X k).app (op ⦋1⦌)
              (diagramCylinderEdge F hF₀ hF₁).edge = _
          rw [h2]; rfl
        rw [← h3]; exact h1
      exact isIso_homMk_edge_of_eq (eB.map (PointwiseIsomorphisms.evaluation K X k)) hEq.symm
  have hHom₀ : AreHomotopic c₀ c₀' :=
    (areHomotopic_iff_functionSpaceIsoClass_eq c₀ c₀').2
      (Quotient.sound ⟨asIso (diagramCylinderHom H hH₀ rfl)⟩)
  let : (simplicialOvercategory b₁).Quasicategory := quasicategory_simplicialOvercategory b₁
  let : (fatOvercategory b₁).Quasicategory := quasicategory_fatOvercategory b₁
  let cmp := fatOvercategoryComparison b₁
  have hcmpCE : SimplicialMap.IsCategoricalEquivalence cmp :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_fatOvercategoryComparison b₁)
  let : (SSet.mapHomotopyCategory cmp).IsEquivalence := hcmpCE.isEquivalence_mapHomotopyCategory
  let v := (SSet.mapHomotopyCategory cmp).objPreimage
    (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (fatConePoint c₀' hc₀'b)))
  let hvIso := (SSet.mapHomotopyCategory cmp).objObjPreimageIso
    (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (fatConePoint c₀' hc₀'b)))
  let v0 : (simplicialOvercategory b₁) _⦋0⦌ := SSet.HomotopyCategory.objEquiv v
  let q₀'' := (simplicialOvercategoryVertexEquiv b₁ v0).val
  have hq₀''b : simplicialLeftConeDiagram.app K ≫ q₀'' = b₁ :=
    (simplicialOvercategoryVertexEquiv b₁ v0).property
  have hq₀''fat : fatJoinInr Δ[0] K ≫ (j ≫ q₀'') = b₁ := by
    rw [← Category.assoc, fatJoinInr_comparison]
    exact hq₀''b
  have hcmpV : cmp.app (op ⦋0⦌) v0 = SSet.yonedaEquiv (fatConePoint (j ≫ q₀'') hq₀''fat) := by
    let t := SSet.yonedaEquiv.symm v0
    have h1 : t ≫ cmp = fatConePoint (j ≫ q₀'') hq₀''fat := by
      apply (fatOvercategoryHomEquiv b₁ Δ[0]).injective
      apply Subtype.ext
      rw [fatOvercategoryHomEquiv_comparison, fatConePoint_val]
      exact congrArg (fatJoinComparison Δ[0] K ≫ ·)
        (simplicialOvercategoryVertexEquiv_apply_val b₁ v0).symm
    rw [← h1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hvIso' : SSet.HomotopyCategory.mk (SSet.yonedaEquiv (fatConePoint (j ≫ q₀'') hq₀''fat)) ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (fatConePoint c₀' hc₀'b)) := by
    refine eqToIso ?_ ≪≫ hvIso
    change _ = (SSet.mapHomotopyCategory cmp).obj v
    rw [← hcmpV]
    exact congrArg (SSet.mapHomotopyCategory cmp).obj
      (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
  have hHomQ₀''c₀' : AreHomotopic (j ≫ q₀'') c₀' :=
    areHomotopic_fatCones_of_iso (j ≫ q₀'') c₀' hq₀''fat hc₀'b hvIso'
  have hHomQ₀Q₀'' : AreHomotopic q₀ q₀'' :=
    areHomotopic_of_compareCone (hHom₀.trans hHomQ₀''c₀'.symm)
  have hq₀''Lim : IsLimitDiagram q₀'' := (isLimitDiagram_iff_of_areHomotopic hHomQ₀Q₀'').1 hq₀
  have hHomQ₀''Q₁ : AreHomotopic q₀'' q₁ :=
    areHomotopic_of_compareCone (areHomotopic_fatCones_same_base (j ≫ q₀'') c₁ hq₀''fat hc₁b
      (fatConePoint_isHFinal_of_eq q₀'' hq₀''Lim hq₀''b hq₀''fat)
      (fatConePoint_isHFinal q₁ hq₁))
  exact hHomQ₀Q₀''.trans hHomQ₀''Q₁

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_iso_of_op {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (h : Nonempty (SSet.HomotopyCategory.mk (X := X.op) (SSet.opObjEquiv.symm x) ≅
      SSet.HomotopyCategory.mk (X := X.op) (SSet.opObjEquiv.symm y))) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨e⟩ := h
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom e.inv
  have hfg : SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g =
      SSet.HomotopyCategory.homMk (Edge.id (SSet.opObjEquiv.symm x)) := by
    rw [hf, hg, e.hom_inv_id, SSet.HomotopyCategory.homMk_id]
  have hgf : SSet.HomotopyCategory.homMk g ≫ SSet.HomotopyCategory.homMk f =
      SSet.HomotopyCategory.homMk (Edge.id (SSet.opObjEquiv.symm y)) := by
    rw [hf, hg, e.inv_hom_id, SSet.HomotopyCategory.homMk_id]
  obtain ⟨t₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hfg
  obtain ⟨t₂⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hgf
  let f' : X.Edge y x := Edge.mk (SSet.opObjEquiv f.edge)
    (by
      rw [SSet.δ_opObjEquiv]
      exact (congrArg SSet.opObjEquiv f.tgt_eq).trans (Equiv.apply_symm_apply _ _))
    (by
      rw [SSet.δ_opObjEquiv]
      exact (congrArg SSet.opObjEquiv f.src_eq).trans (Equiv.apply_symm_apply _ _))
  let g' : X.Edge x y := Edge.mk (SSet.opObjEquiv g.edge)
    (by
      rw [SSet.δ_opObjEquiv]
      exact (congrArg SSet.opObjEquiv g.tgt_eq).trans (Equiv.apply_symm_apply _ _))
    (by
      rw [SSet.δ_opObjEquiv]
      exact (congrArg SSet.opObjEquiv g.src_eq).trans (Equiv.apply_symm_apply _ _))
  have hopf : opEdge f' = f := Edge.ext (Equiv.symm_apply_apply SSet.opObjEquiv f.edge)
  have hopg : opEdge g' = g := Edge.ext (Equiv.symm_apply_apply SSet.opObjEquiv g.edge)
  have t₁' : Edge.CompStruct g' f' (Edge.id x) :=
    unopTriangle (by simpa only [hopf, hopg, opEdge_id] using t₁)
  have t₂' : Edge.CompStruct f' g' (Edge.id y) :=
    unopTriangle (by simpa only [hopf, hopg, opEdge_id] using t₂)
  exact ⟨{
    hom := SSet.HomotopyCategory.homMk g'
    inv := SSet.HomotopyCategory.homMk f'
    hom_inv_id := (SSet.HomotopyCategory.homMk_comp_homMk t₁').trans (SSet.HomotopyCategory.homMk_id x)
    inv_hom_id := (SSet.HomotopyCategory.homMk_comp_homMk t₂').trans (SSet.HomotopyCategory.homMk_id y)
  }⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_op {A X : SSet.{u}} [X.Quasicategory] {f g : A ⟶ X}
    (h : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g)) : AreHomotopic f g := by
  let e : ((ihom A).obj X).op ≅ (ihom A.op).obj X.op := oppositeFunctionSpace A X
  let : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory A X
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  obtain ⟨iso⟩ := Quotient.exact h
  have iso' : SSet.HomotopyCategory.mk (X := ((ihom A).obj X).op)
      (SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv A X f)) ≅
      SSet.HomotopyCategory.mk (X := ((ihom A).obj X).op)
      (SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv A X g)) := by
    let F := SSet.mapHomotopyCategory e.inv
    have hf : F.obj (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A.op X.op
        (SSet.opFunctor.map f))) =
        SSet.HomotopyCategory.mk (X := ((ihom A).obj X).op)
          (SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv A X f)) := by
      change SSet.HomotopyCategory.mk (e.inv.app (op ⦋0⦌) _) = _
      rw [← oppositeFunctionSpace_vertex f]
      exact congrArg SSet.HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) _)
    have hg : F.obj (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A.op X.op
        (SSet.opFunctor.map g))) =
        SSet.HomotopyCategory.mk (X := ((ihom A).obj X).op)
          (SSet.opObjEquiv.symm (SSet.functionSpaceVertexEquiv A X g)) := by
      change SSet.HomotopyCategory.mk (e.inv.app (op ⦋0⦌) _) = _
      rw [← oppositeFunctionSpace_vertex g]
      exact congrArg SSet.HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) _)
    exact (eqToIso hf).symm ≪≫ F.mapIso iso ≪≫ eqToIso hg
  exact Quotient.sound (nonempty_iso_of_op ⟨iso'⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Two colimit diagrams in a quasicategory with the same base are homotopic. -/
theorem areHomotopic_of_isColimitDiagram_same_base {K X : SSet.{u}} [X.Quasicategory]
    {q₀ q₁ : simplicialRightCone K ⟶ X} (hq₀ : IsColimitDiagram q₀) (hq₁ : IsColimitDiagram q₁)
    (hbase : simplicialRightConeDiagram.app K ≫ q₀ = simplicialRightConeDiagram.app K ≫ q₁) :
    AreHomotopic q₀ q₁ := by
  let : X.op.Quasicategory := quasicategory_op
  let p₀ : simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ X.op := oppositeCoconeDiagram (K := K) q₀
  let p₁ : simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ X.op := oppositeCoconeDiagram (K := K) q₁
  have hp₀ : IsLimitDiagram p₀ := (isColimitDiagram_iff_isLimitDiagram_opposite q₀).1 hq₀
  have hp₁ : IsLimitDiagram p₁ := (isColimitDiagram_iff_isLimitDiagram_opposite q₁).1 hq₁
  have hbaseOp : simplicialLeftConeDiagram.app K.op ≫ p₀ =
      simplicialLeftConeDiagram.app K.op ≫ p₁ := by
    change simplicialJoinInr Δ[0] K.op ≫ p₀ = simplicialJoinInr Δ[0] K.op ≫ p₁
    rw [oppositeCoconeDiagram_restrict, oppositeCoconeDiagram_restrict]
    exact congrArg SSet.opFunctor.map hbase
  have hOp : AreHomotopic p₀ p₁ :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hp₀ hp₁
      (hbaseOp ▸ AreHomotopic.refl _)
  have hOp' : AreHomotopic (SSet.opFunctor.map q₀) (SSet.opFunctor.map q₁) := by
    have h := hOp.comp_left (oppositeUnderJoinSimplexIso K ⦋0⦌).hom
    simpa only [p₀, p₁, oppositeCoconeDiagram, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp] using h
  exact areHomotopic_of_op hOp'

end ConeHomotopy

/-! ### HTT Corollary 5.3.4.15: κ-small colimits of κ-compact objects are κ-compact -/

section Corollary53415

private theorem hasCardinalLT_op_N {L : SSet.{u}} {κ : Cardinal.{v}}
    (hL : HasCardinalLT L.N κ) : HasCardinalLT L.op.N κ := by
  refine hL.of_injective (fun x ↦ SSet.N.mk (SSet.opObjEquiv x.simplex) ?_) ?_
  · intro hdeg
    rcases hdeg with ⟨m, hm, f, y, hy⟩
    apply x.nonDegenerate
    refine ⟨m, hm, SimplexCategory.rev.map f, SSet.opObjEquiv.symm y, ?_⟩
    have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
      ext i
      change (((f.toOrderHom i.rev.rev).rev).rev : ℕ) = (f.toOrderHom i : ℕ)
      simp
    change SSet.opObjEquiv.symm (L.map (SimplexCategory.rev.map (SimplexCategory.rev.map f)).op y) =
      x.simplex
    rw [hrev, hy]
    exact Equiv.symm_apply_apply SSet.opObjEquiv x.simplex
  · intro x y hxy
    cases x with | mk nx sx =>
    cases y with | mk ny sy =>
    have h1 := congrArg (fun z : L.N ↦ (⟨z.dim, z.simplex⟩ : Σ n, L _⦋n⦌)) hxy
    have hdim : nx = ny := (Sigma.mk.inj_iff.mp h1).1
    subst hdim
    have hs : SSet.opObjEquiv sx.1 = SSet.opObjEquiv sy.1 :=
      eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    have hval := SSet.opObjEquiv.injective hs
    have hsub : sx = sy := Subtype.ext hval
    subst hsub
    rfl

private theorem hasCardinalLT_ulift_N {L : SSet.{u}} {κ : Cardinal.{v}}
    (hL : HasCardinalLT L.N κ) :
    HasCardinalLT ((SSet.uliftFunctor.{u + 1, u}).obj L).N κ :=
  (hasCardinalLT_iff_of_equiv (uliftNonDegenerateEquiv L) κ).2 hL

set_option backward.isDefEq.respectTransparency false in
private def swapExpHom (A B C : SSet.{u}) :
    (ihom A).obj ((ihom B).obj C) ⟶ (ihom B).obj ((ihom A).obj C) :=
  curry (curry ((α_ A B _).inv ≫ ((β_ A B).hom ▷ _) ≫ (α_ B A _).hom ≫
    (B ◁ (ihom.ev A).app ((ihom B).obj C)) ≫ (ihom.ev B).app C))

set_option backward.isDefEq.respectTransparency false in
private theorem swapExpHom_vertex {A B C : SSet.{u}} (f : A ⟶ (ihom B).obj C) :
    (swapExpHom A B C).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv A ((ihom B).obj C) f) =
      SSet.functionSpaceVertexEquiv B ((ihom A).obj C) (transposeFamily f) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, swapExpHom, uncurry_curry, uncurry_curry,
    uncurry_vertex, uncurry_natural_left, transposeFamily, uncurry_curry]
  have hf : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A ((ihom B).obj C) f)) =
      fst A Δ[0] ≫ f := uncurry_vertex f
  have h1 : (A ◁ (B ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A ((ihom B).obj C) f))) ≫
      (α_ A B _).inv ≫ ((β_ A B).hom ▷ _) ≫ (α_ B A _).hom ≫
      (B ◁ (ihom.ev A).app ((ihom B).obj C)) ≫ (ihom.ev B).app C =
      (α_ A B Δ[0]).inv ≫ ((β_ A B).hom ▷ Δ[0]) ≫ (α_ B A Δ[0]).hom ≫
      (B ◁ (fst A Δ[0] ≫ f)) ≫ (ihom.ev B).app C := by
    rw [← hf, uncurry_eq]
    simp only [← Category.assoc]
    refine congrArg (· ≫ (ihom.ev B).app C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd]
      simp only [← Category.assoc]
      refine congrArg (· ≫ (ihom.ev A).app ((ihom B).obj C)) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, uncurry_eq]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev B).app C) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ f) ?_
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_transpose {A B C : SSet.{u}} [C.Quasicategory]
    {f g : A ⟶ (ihom B).obj C} (h : AreHomotopic (transposeFamily f) (transposeFamily g)) :
    AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  obtain ⟨iso⟩ := Quotient.exact h
  have hf : (SSet.mapHomotopyCategory (swapExpHom B A C)).obj
      (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B ((ihom A).obj C) (transposeFamily f))) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A ((ihom B).obj C) f) := by
    change SSet.HomotopyCategory.mk ((swapExpHom B A C).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv B ((ihom A).obj C) (transposeFamily f))) = _
    exact congrArg SSet.HomotopyCategory.mk ((swapExpHom_vertex (transposeFamily f)).trans
      (congrArg (SSet.functionSpaceVertexEquiv A ((ihom B).obj C)) (transposeFamily_twice f)))
  have hg : (SSet.mapHomotopyCategory (swapExpHom B A C)).obj
      (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B ((ihom A).obj C) (transposeFamily g))) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A ((ihom B).obj C) g) := by
    change SSet.HomotopyCategory.mk ((swapExpHom B A C).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv B ((ihom A).obj C) (transposeFamily g))) = _
    exact congrArg SSet.HomotopyCategory.mk ((swapExpHom_vertex (transposeFamily g)).trans
      (congrArg (SSet.functionSpaceVertexEquiv A ((ihom B).obj C)) (transposeFamily_twice g)))
  exact Quotient.sound ⟨(eqToIso hf).symm ≪≫
    (SSet.mapHomotopyCategory (swapExpHom B A C)).mapIso iso ≪≫ eqToIso hg⟩

set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_point_vertex {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) :
    (PointwiseIsomorphisms.evaluation (Δ[0] : SSet.{u}) X (SSet.stdSimplex.obj₀Equiv.symm 0)).app
      (op ⦋0⦌) (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) X f) = SSet.yonedaEquiv f := by
  have h1 := uncurry_vertex f
  have h2 : SSet.yonedaEquiv.symm
      ((PointwiseIsomorphisms.evaluation (Δ[0] : SSet.{u}) X (SSet.stdSimplex.obj₀Equiv.symm 0)).app
        (op ⦋0⦌) (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) X f)) = f := by
    rw [← SSet.yonedaEquiv_symm_comp]
    unfold PointwiseIsomorphisms.evaluation
    rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
    have hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) X f)) =
        lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫
          ((Δ[0] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ f)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [hl, Category.assoc, ← uncurry_eq, h1, lift_fst_assoc, Category.id_comp]
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv h2)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_point_vertex {A B : SSet.{u}} [B.Quasicategory]
    {f g : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B} (h : AreHomotopic f g) :
    AreHomotopic ((SSet.functionSpaceVertexEquiv A B).symm (SSet.yonedaEquiv f))
      ((SSet.functionSpaceVertexEquiv A B).symm (SSet.yonedaEquiv g)) := by
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  obtain ⟨iso⟩ := Quotient.exact h
  let ev0 := PointwiseIsomorphisms.evaluation (Δ[0] : SSet.{u}) ((ihom A).obj B)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hf : (SSet.mapHomotopyCategory ev0).obj
      (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) ((ihom A).obj B) f)) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A B
        ((SSet.functionSpaceVertexEquiv A B).symm (SSet.yonedaEquiv f))) := by
    change SSet.HomotopyCategory.mk (ev0.app (op ⦋0⦌) _) = _
    exact congrArg SSet.HomotopyCategory.mk
      ((evaluation_point_vertex f).trans (Equiv.apply_symm_apply _ _).symm)
  have hg : (SSet.mapHomotopyCategory ev0).obj
      (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) ((ihom A).obj B) g)) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A B
        ((SSet.functionSpaceVertexEquiv A B).symm (SSet.yonedaEquiv g))) := by
    change SSet.HomotopyCategory.mk (ev0.app (op ⦋0⦌) _) = _
    exact congrArg SSet.HomotopyCategory.mk
      ((evaluation_point_vertex g).trans (Equiv.apply_symm_apply _ _).symm)
  exact Quotient.sound ⟨(eqToIso hf).symm ≪≫ (SSet.mapHomotopyCategory ev0).mapIso iso ≪≫ eqToIso hg⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.3.4.15.** Let `C` be an ∞-category admitting small `κ`-filtered colimits
and let `p : L▷ ⟶ C` be a `κ`-small colimit diagram whose vertices in `L` are all `κ`-compact.
Then the cone apex `colimitConeApex p` is `κ`-compact. -/
theorem IsKappaCompactObject.of_isColimitDiagram {C L : SSet.{u}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u, u, w} C κ)
    (hL : HasCardinalLT L.N κ)
    (p : simplicialRightCone L ⟶ C) (hp : IsColimitDiagram p)
    (hBase : ∀ l : L _⦋0⦌,
      IsKappaCompactObject.{u, u, w} κ
        ((simplicialRightConeDiagram.app L ≫ p).app (op ⦋0⦌) l)) :
    IsKappaCompactObject.{u, u, w} κ (colimitConeApex p) := by
  let : C.Quasicategory := hC.quasicategory
  let : C.op.Quasicategory := quasicategory_op
  refine ⟨hC, fun {K} _ hK c hc ↦ ?_⟩
  let F := SSet.uliftFunctor.{u + 1, u}
  let I : SSet.{u + 1} := F.obj K
  let M : SSet.{u + 1} := F.obj L.op
  let : FunctorToTypes.Small.{u} I := fun d ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{u} M := fun d ↦ small_of_injective ULift.down_injective
  have hI : IsKappaFiltered I κ := (isKappaFiltered_iff_shared I κ).2
    ((isKappaFiltered_ulift_iff K κ).2 ((isKappaFiltered_iff_shared K κ).1 hK))
  have hM : HasCardinalLT M.N κ := hasCardinalLT_ulift_N (hasCardinalLT_op_N hL)
  let cLift : simplicialRightCone I ⟶ F.obj C :=
    (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ F.map c
  let pOp : simplicialLeftCone L.op ⟶ C.op := oppositeCoconeDiagram (K := L) p
  -- The limit cone `q : Mᐊ ⟶ Fun(I▷, spaces.{u})` sending `l ↦ compactTestCone (p(l)) c`.
  let q : simplicialLeftCone M ⟶ (ihom (simplicialRightCone I)).obj spaces.{u} :=
    (printedYonedaLiftedConeIso L.op).inv ≫
      F.map pOp ≫
      covariantYonedaFamily C ≫
      (pre cLift).app spaces.{u}
  have hqYon : IsLimitDiagram ((printedYonedaLiftedConeIso L.op).inv ≫
      F.map pOp ≫ printedYonedaEmbedding C.op) :=
    isLimitDiagram_printedYoneda pOp
      ((isColimitDiagram_iff_isLimitDiagram_opposite p).1 hp)
  have hq : IsLimitDiagram q := by
    apply limitDiagram_of_pointwise
    intro t
    have hcomp : q ≫ evalAtVertex t spaces.{u} =
        ((printedYonedaLiftedConeIso L.op).inv ≫
          F.map pOp ≫ printedYonedaEmbedding C.op) ≫
          evalAtVertex ((F.map (opFunctorCompOpFunctorIso.app C).inv).app (op ⦋0⦌)
            (cLift.app (op ⦋0⦌) t)) spaces.{u} := by
      dsimp only [q, covariantYonedaFamily]
      simp only [Category.assoc, evalAtVertex_pre]
      rfl
    rw [hcomp]
    exact isLimitDiagram_evalAtVertex_spaceFamily hqYon _
  -- Compute the vertex evaluations of `q`.
  have hqVertex (z : C _⦋0⦌) :
      (covariantYonedaFamily C ≫ (pre cLift).app spaces.{u}).app (op ⦋0⦌)
        (ULift.up (SSet.opObjEquiv.symm z)) =
        SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u} (compactTestCone z c) := by
    change ((pre cLift).app spaces.{u}).app (op ⦋0⦌)
      ((covariantYonedaFamily C).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm z))) = _
    rw [covariantYonedaFamily_vertex, functionSpaceVertexEquiv_pre]
    rfl
  have hqBaseVertex (m : M _⦋0⦌) :
      IsColimitDiagram ((SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}).symm
        ((simplicialLeftConeDiagram.app M ≫ q).app (op ⦋0⦌) m)) := by
    let l : L _⦋0⦌ := SSet.opObjEquiv m.down
    have hm : m = ULift.up (SSet.opObjEquiv.symm l) := ULift.ext (Equiv.symm_apply_apply _ _).symm
    have hrest : simplicialLeftConeDiagram.app L.op ≫ pOp =
        SSet.opFunctor.map (simplicialRightConeDiagram.app L ≫ p) :=
      oppositeCoconeDiagram_restrict (K := L) p
    have hv : ((simplicialLeftConeDiagram.app M ≫ (printedYonedaLiftedConeIso L.op).inv ≫
        F.map pOp).app (op ⦋0⦌) m) =
        ULift.up (SSet.opObjEquiv.symm ((simplicialRightConeDiagram.app L ≫ p).app (op ⦋0⦌) l)) := by
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp, hrest, hm]
      rfl
    have heq : (simplicialLeftConeDiagram.app M ≫ q).app (op ⦋0⦌) m =
        SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}
          (compactTestCone ((simplicialRightConeDiagram.app L ≫ p).app (op ⦋0⦌) l) c) := by
      dsimp only [q]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      change (covariantYonedaFamily C ≫ (pre cLift).app spaces.{u}).app (op ⦋0⦌)
        (((simplicialLeftConeDiagram.app M ≫ (printedYonedaLiftedConeIso L.op).inv) ≫ F.map pOp).app
          (op ⦋0⦌) m) = _
      rw [Category.assoc (simplicialLeftConeDiagram.app M), hv, hqVertex]
    rw [heq, Equiv.symm_apply_apply]
    exact (hBase l).2 hK c hc
  have hqApex : (SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}).symm
      (SSet.yonedaEquiv (simplicialLeftConePoint.app M ≫ q)) =
      compactTestCone (colimitConeApex p) c := by
    have hv : SSet.yonedaEquiv (simplicialLeftConePoint.app M ≫
        (printedYonedaLiftedConeIso L.op).inv ≫ F.map pOp) =
        ULift.up (SSet.opObjEquiv.symm (colimitConeApex p)) := by
      have h1 : simplicialLeftConePoint.app M ≫ (printedYonedaLiftedConeIso L.op).inv =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ F.map (simplicialLeftConePoint.app L.op) := by
        apply (Iso.comp_inv_eq _).2
        rw [Category.assoc]
        apply (Iso.eq_inv_comp _).2
        exact (uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ L.op).symm
      rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp]
      have hApexOp : simplicialLeftConePoint.app L.op ≫ pOp =
          (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
            SSet.opFunctor.map (simplicialRightConePoint.app L ≫ p) := by
        change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] L.op ≫
          ((oppositeUnderJoinSimplexIso L ⦋0⦌).inv ≫ SSet.opFunctor.map p) = _
        have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso L ⦋0⦌).inv)
          (oppositeUnderJoinSimplexIso_free L ⦋0⦌)
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
        have h₂ := congrArg ((SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h₁
        rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
        rw [← Category.assoc, ← h₂, Category.assoc, ← Functor.map_comp]
        rfl
      have hconst : simplicialRightConePoint.app L ≫ p = SSet.const (colimitConeApex p) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [hApexOp, hconst]
      have hop : (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
          SSet.opFunctor.map (SSet.const (colimitConeApex p) : (Δ[0] : SSet.{u}) ⟶ C) =
          SSet.const (SSet.opObjEquiv.symm (colimitConeApex p)) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
        change SSet.opObjEquiv.symm (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (colimitConeApex p)) = _
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
          op_id, C.map_id]
        rfl
      rw [hop, SSet.yonedaEquiv_comp]
      change ULift.up (C.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (SSet.opObjEquiv.symm (colimitConeApex p))) = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
        op_id, C.op.map_id]
      rfl
    have heq : SSet.yonedaEquiv (simplicialLeftConePoint.app M ≫ q) =
        SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}
          (compactTestCone (colimitConeApex p) c) := by
      dsimp only [q]
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp,
        Category.assoc (simplicialLeftConePoint.app M), hv, hqVertex]
    rw [heq, Equiv.symm_apply_apply]
  -- Define the colimit-replacement cone `r : Mᐊ ⟶ Fun(I▷, spaces.{u})`.
  let s := spaceColimitDiagramSection I
  have hs : s ≫ colimitDiagramRestriction I spaces.{u} = 𝟙 _ :=
    spaceColimitDiagramSection_restriction I
  let r : simplicialLeftCone M ⟶ (ihom (simplicialRightCone I)).obj spaces.{u} :=
    q ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} ≫ s ≫ (colimitDiagrams I spaces.{u}).ι
  have hsr : s ≫ (colimitDiagrams I spaces.{u}).ι ≫
      (pre (simplicialRightConeDiagram.app I)).app spaces.{u} = 𝟙 ((ihom ((𝟭 SSet).obj I)).obj spaces.{u}) := by
    change s ≫ colimitDiagramRestriction I spaces.{u} = 𝟙 _
    exact hs
  -- `r` is a limit diagram by pointwise checking and HTT Proposition 5.3.3.3.
  have hr : IsLimitDiagram r := by
    apply limitDiagram_of_pointwise
    intro t
    rcases simplicialJoin_vertex_cases (SSet.yonedaEquiv.symm t) with ⟨y, hy⟩ | ⟨x, hx⟩
    · have ht : (simplicialRightConeDiagram.app I).app (op ⦋0⦌) (SSet.yonedaEquiv y) = t := by
        have := congrArg SSet.yonedaEquiv hy
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at this
        exact this.symm
      rw [← ht]
      have hcomp : r ≫ evalAtVertex ((simplicialRightConeDiagram.app I).app (op ⦋0⦌)
            (SSet.yonedaEquiv y)) spaces.{u} =
          q ≫ evalAtVertex ((simplicialRightConeDiagram.app I).app (op ⦋0⦌)
            (SSet.yonedaEquiv y)) spaces.{u} := by
        dsimp only [r]
        rw [← evalAtVertex_pre (simplicialRightConeDiagram.app I)]
        simp only [Category.assoc]
        rw [← Category.assoc ((colimitDiagrams I spaces.{u}).ι),
          ← Category.assoc s, hsr]
        change q ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} ≫
          𝟙 _ ≫ evalAtVertex (SSet.yonedaEquiv y) spaces.{u} = _
        rw [Category.id_comp]
      rw [hcomp]
      exact isLimitDiagram_evalAtVertex_spaceFamily hq _
    · have ht : t = coneApex I := by
        have hx0 : x = 𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hx0, Category.id_comp] at hx
        have := congrArg SSet.yonedaEquiv hx
        rw [Equiv.apply_symm_apply] at this
        rw [this]
        change SSet.yonedaEquiv (simplicialJoinInr I (Δ[0] : SSet.{u + 1})) = coneApex I
        rw [← Category.id_comp (simplicialJoinInr I (Δ[0] : SSet.{u + 1})), SSet.yonedaEquiv_comp]
        exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      rw [ht]
      have hcomp : r ≫ evalAtVertex (coneApex I) spaces.{u} =
          (q ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u}) ≫ spaceColimitFunctor I := by
        dsimp only [r]
        rw [← colimitFunctorFromSection_spaceColimitDiagramSection I, colimitFunctor_eq_apex]
        simp only [Category.assoc]
        rfl
      rw [hcomp]
      exact hI.isLimitDiagram_spaceColimitFunctor hM _
        (isLimitDiagram_spaceFamily_pre (simplicialRightConeDiagram.app I) hq)
  -- The bases `q|_M` and `r|_M` are homotopic because their transposes are colimit diagrams on `I▷`
  -- with the exact same base on `I`.
  let qBase : M ⟶ (ihom (simplicialRightCone I)).obj spaces.{u} :=
    simplicialLeftConeDiagram.app M ≫ q
  let rBase : M ⟶ (ihom (simplicialRightCone I)).obj spaces.{u} :=
    simplicialLeftConeDiagram.app M ≫ r
  let q' : simplicialRightCone I ⟶ (ihom M).obj spaces.{u} := transposeFamily qBase
  let r' : simplicialRightCone I ⟶ (ihom M).obj spaces.{u} := transposeFamily rBase
  have hq'Col : IsColimitDiagram q' := by
    refine colimitDiagram_of_pointwise fun m ↦ ?_
    dsimp only [q']
    rw [transposeFamily_apply]
    exact hqBaseVertex m
  have hr'Col : IsColimitDiagram r' := by
    refine colimitDiagram_of_pointwise fun m ↦ ?_
    dsimp only [r']
    rw [transposeFamily_apply, ← diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1
      ((qBase ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} ≫ s).app (op ⦋0⦌) m).property
  have hSameBase : simplicialRightConeDiagram.app I ≫ q' = simplicialRightConeDiagram.app I ≫ r' := by
    have h1 := transposeFamily_pre (simplicialRightConeDiagram.app I) q'
    have h2 := transposeFamily_pre (simplicialRightConeDiagram.app I) r'
    dsimp only [q', r'] at h1 h2
    rw [transposeFamily_twice] at h1 h2
    have hEq : qBase ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} =
        rBase ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} := by
      dsimp only [rBase, r, qBase]
      simp only [Category.assoc]
      rw [hsr, Category.comp_id]
    have h3 : transposeFamily (simplicialRightConeDiagram.app I ≫ q') =
        transposeFamily (simplicialRightConeDiagram.app I ≫ r') := h1.trans (hEq.trans h2.symm)
    have h4 := congrArg transposeFamily h3
    rwa [transposeFamily_twice, transposeFamily_twice] at h4
  have hHomBase : AreHomotopic qBase rBase :=
    areHomotopic_of_transpose (areHomotopic_of_isColimitDiagram_same_base hq'Col hr'Col hSameBase)
  -- Now `q` and `r` are limit diagrams with homotopic bases, hence homotopic!
  have hHomQR : AreHomotopic q r :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hq hr hHomBase
  -- Restrict to the cone apex: `q(-∞)` is homotopic to `r(-∞)` as cones `I▷ ⟶ spaces.{u}`!
  have hHomApex : AreHomotopic
      ((SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}).symm
        (SSet.yonedaEquiv (simplicialLeftConePoint.app M ≫ q)))
      ((SSet.functionSpaceVertexEquiv (simplicialRightCone I) spaces.{u}).symm
        (SSet.yonedaEquiv (simplicialLeftConePoint.app M ≫ r))) :=
    areHomotopic_point_vertex (hHomQR.comp_left (simplicialLeftConePoint.app M))
  rw [← hqApex]
  refine (isColimitDiagram_iff_of_areHomotopic hHomApex).2 ?_
  rw [← diagramVertexEquiv_eq]
  have hrMem : SSet.yonedaEquiv (simplicialLeftConePoint.app M ≫ r) ∈
      (colimitDiagrams I spaces.{u}).obj (op ⦋0⦌) := by
    dsimp only [r]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact ((q ≫ (pre (simplicialRightConeDiagram.app I)).app spaces.{u} ≫ s).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialLeftConePoint.app M))).property
  exact (mem_colimitDiagrams_vertex _).1 hrMem

/-- Universe-polymorphic variant of HTT Corollary 5.3.4.15 for a small regular cardinal
`κ : Cardinal.{u}` and an ambient quasicategory `C : SSet.{u + 1}`. -/
theorem IsKappaCompactObject.of_isColimitDiagram_smallCardinal
    {C L : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, w} C κ)
    (hL : HasCardinalLT L.N κ)
    (p : simplicialRightCone L ⟶ C) (hp : IsColimitDiagram p)
    (hBase : ∀ l : L _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, w} κ
        ((simplicialRightConeDiagram.app L ≫ p).app (op ⦋0⦌) l)) :
    IsKappaCompactObject.{u + 1, u, w} κ (colimitConeApex p) := by
  have h := IsKappaCompactObject.of_isColimitDiagram (κ := Cardinal.lift.{u + 1} κ)
    (hasSmallKappaFilteredColimits_lift_iff.2 hC)
    ((hasCardinalLT_lift_iff L.N κ).2 hL) p hp
    (fun l ↦ isKappaCompactObject_lift_iff.2 (hBase l))
  exact isKappaCompactObject_lift_iff.1 h

end Corollary53415

end

end HigherToposTheory
