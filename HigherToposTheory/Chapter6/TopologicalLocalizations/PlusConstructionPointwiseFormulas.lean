module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionUnit

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionFibers
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionUnit

/-!
# Pointwise formulas for `π_*` and `ρ!` in the plus construction

Formalization of the pointwise formulas in
[HTT Remark 6.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=598) and
[HTT Remark 6.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
(April 9, 2017, printed pp. 580–581). In Construction 6.2.2.9 the plus construction is
`F† = ρ! π_* e^* F`; the printed display labels the last arrow `π!` (source erratum, Hub #3163).

- `exists_colimitDiagram_of_isLeftKan_toTerminal`: a left Kan extension along a map to a terminal
  simplicial set is a colimit cone over the source, with the target value as its apex.
- `exists_limitDiagram_projectionRightExtension_fiber` (**HTT Remark 6.2.2.10**): for every
  presheaf `F ∈ P(C⁺)` and every vertex `y = (C, C⁽⁰⁾_{/C})` of `Cov(C)`, the value
  `(π_* F)(y)` is the apex of a limit cone over the restriction of `F` to the strict fiber
  `π⁻¹{y}`.
- `exists_limitDiagram_projectionRightExtension_sieve` (**HTT Remark 6.2.2.10**): the same value
  is the apex of a limit cone over `C′ ↦ F(C′ → C, C⁽⁰⁾_{/C})` on the sieve `C⁽⁰⁾_{/C}`.
- `exists_colimitDiagram_forgetLeftExtension_fiber` (**HTT Remark 6.2.2.11**): for every presheaf
  `F ∈ P(Cov(C))` and every vertex `C` of `C`, the value `(ρ! F)(C)` is the apex of a colimit
  cone over the restriction of `F` to the opposite `(ρ⁻¹{C})ᵒᵖ` of the strict fiber.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.LeftKanExtension
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Left Kan extensions to a point -/

set_option maxHeartbeats 800000 in
/-- A left Kan extension of `F : K ⟶ D` along a map `δ : K ⟶ T` to a terminal simplicial set
gives a colimit cone over `F` whose apex is the value of the extension at the unique vertex.
The cone is obtained by restricting a comma colimit cone along a cofinal map. -/
theorem exists_colimitDiagram_of_isLeftKan_toTerminal {K T D : SSet.{v}} [K.Quasicategory]
    [D.Quasicategory] (hT : IsTerminal T) {δ : K ⟶ T} {F : K ⟶ D} (β : LeftExtension δ F)
    (hβ : β.IsLeftKan) (t : T _⦋0⦌) :
    ∃ q : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ q = F ∧
      simplicialRightConePoint.app K ≫ q = SSet.const (β.target.app (op ⦋0⦌) t) ∧
      IsColimitDiagram q := by
  obtain rfl : δ = hT.from K := hT.hom_ext _ _
  let eT : T ≅ (Δ[0] : SSet.{v}) := hT.uniqueUpToIso stdSimplex.isTerminalObj₀
  let Cyl := LeftExtensionCylinder (hT.from K)
  let cylIso : Cyl ≅ LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) :=
    { hom := (LeftExtensionCylinder.isPushout (hT.from K)).desc
        (LeftExtensionCylinder.prismIn _) (eT.hom ≫ LeftExtensionCylinder.targetIn _) (by
          rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
          exact congrArg (· ≫ LeftExtensionCylinder.targetIn _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _))
      inv := (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).desc
        (LeftExtensionCylinder.prismIn _) (eT.inv ≫ LeftExtensionCylinder.targetIn _) (by
          rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
          exact congrArg (· ≫ LeftExtensionCylinder.targetIn _) (hT.hom_ext _ _))
      hom_inv_id := by
        apply (LeftExtensionCylinder.isPushout (hT.from K)).hom_ext
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inl_desc,
            (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inl_desc,
            Category.comp_id]
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc,
            Category.assoc,
            (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).hom_ext
        · rw [← Category.assoc,
            (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inl_desc,
            (LeftExtensionCylinder.isPushout (hT.from K)).inl_desc, Category.comp_id]
        · rw [← Category.assoc,
            (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc,
            Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc,
            Iso.inv_hom_id_assoc, Category.comp_id] }
  let toCone : Cyl ⟶ simplicialRightCone K :=
    cylIso.hom ≫ (leftExtensionCylinderPointIsoFatJoin_unit K).hom ≫ fatJoinComparison K Δ[0]
  have : IsIso cylIso.hom := Iso.isIso_hom cylIso
  have hToCone : SSet.categoricalEquivalences toCone :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso cylIso.hom)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso (leftExtensionCylinderPointIsoFatJoin_unit K).hom)
        (categoricalEquivalences_fatJoinComparison K Δ[0]))
  have hcomp : LeftExtensionCylinder.targetIn (hT.from K) ≫ toCone =
      eT.hom ≫ simplicialJoinInr K (Δ[0] : SSet.{v}) := by
    dsimp only [toCone]
    have h1 : LeftExtensionCylinder.targetIn (hT.from K) ≫ cylIso.hom =
        eT.hom ≫ LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) :=
      (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc _ _ _
    have h2 : LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) ≫
        (leftExtensionCylinderPointIsoFatJoin_unit K).hom = fatJoinInr K Δ[0] :=
      (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc _ _ _
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (LeftExtensionCylinder.targetIn _),
      h2, fatJoinInr_comparison]
  let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
  let : (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{v})).Quasicategory :=
    quasicategory_simplicialJoin K Δ[0]
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  -- Factor the comparison as an inner anodyne map followed by an inner fibration.
  let fac := factorizationData innerAnodyneExtensions innerFibrations toCone
  have hi : innerAnodyneExtensions fac.i := fac.hi
  let : InnerFibration fac.p := ⟨fac.hp⟩
  let : fac.Z.Quasicategory := quasicategory_of_innerFibration fac.p
  let : Mono fac.i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  have hi_cat : SSet.categoricalEquivalences fac.i := hi.categoricalEquivalence
  have hp_cat : SSet.categoricalEquivalences fac.p :=
    SSet.categoricalEquivalences.of_precomp fac.i fac.p hi_cat (by rw [fac.fac]; exact hToCone)
  let : (Δ[1] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection (hT.from K)) fac.i
      (terminal.from (Δ[1] : SSet.{v})) (terminal.from fac.Z) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty fac.i (terminal.from (Δ[1] : SSet.{v})) :=
    hi _ (mem_innerFibrations _)
  let p : fac.Z ⟶ Δ[1] := sq.lift
  have hk : fac.i ≫ p = LeftExtensionCylinder.projection (hT.from K) := sq.fac_left
  obtain ⟨G, hGk, hGkan⟩ := hβ.exists_factorization_diagram p fac.i hi_cat hk
  -- The image of the target vertex is final in the factorization.
  let vZ : fac.Z _⦋0⦌ := (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i).app (op ⦋0⦌) t
  have hvZ_p : fac.p.app (op ⦋0⦌) vZ = LeanFormalizations.Quasicategories.rightConeApex K := by
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i ≫ fac.p).app (op ⦋0⦌) t = _
    rw [fac.fac, hcomp]
    have ht0 : eT.hom.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change (simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌) (eT.hom.app (op ⦋0⦌) t) = _
    rw [ht0]; rfl
  have hvZ_final : IsFinal fac.Z vZ := by
    rw [← SimplicialMap.isHFinal_iff_isFinal]
    have hApex : SimplicialMap.IsHFinal (LeanFormalizations.Quasicategories.rightConeApex K) :=
      (SimplicialMap.isHFinal_iff_isFinal (LeanFormalizations.Quasicategories.rightConeApex K)).2
        (LeanFormalizations.Quasicategories.isFinal_rightConeApex K)
    exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences fac.p).2 hp_cat)
        vZ).1 (hvZ_p.symm ▸ hApex)
  have hProj_rlp : (monomorphisms SSet.{v}).rlp
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm vZ)) := by
    have hSh := (isFinal_iff_rlp_leftJoinExtensionsProjection vZ).1 hvZ_final
    have hEqProj : ∀ {a b : (Δ[0] : SSet.{v}) ⟶ fac.Z} (hab : a = b),
        (eqToIso (congrArg leftJoinExtensions hab)).hom ≫ leftJoinExtensionsProjection b =
          leftJoinExtensionsProjection a := by
      rintro a _ rfl; simp
    have hIso : Arrow.mk (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm vZ)) ≅
        Arrow.mk (leftJoinExtensionsProjection (SSet.const vZ)) :=
      Arrow.isoMk
        (simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm vZ) ≪≫
          eqToIso (congrArg leftJoinExtensions (SSet.yonedaEquiv_symm_zero vZ)))
        (Iso.refl fac.Z) (by
          simp only [Arrow.mk_hom, Iso.trans_hom, Iso.refl_hom, Category.assoc]
          rw [hEqProj (SSet.yonedaEquiv_symm_zero vZ), simplicialOvercategoryIsoShared_projection]
          exact (Category.comp_id _).symm)
    exact ((monomorphisms SSet.{v}).rlp.arrow_mk_iso_iff hIso).2 hSh
  -- The comma projection at the final vertex is a trivial fibration.
  let I := relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm vZ)
  let πI : I ⟶ zeroFiber p := linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm vZ)
  have hπ_rlp : (monomorphisms SSet.{v}).rlp πI :=
    (monomorphisms SSet.{v}).rlp.of_isPullback
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm vZ))
        (zeroFiberInclusion p)) hProj_rlp
  have hπ_cat : SSet.categoricalEquivalences πI :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hπ_rlp
  -- The source maps to the zero fiber by a categorical equivalence.
  let sZero : K ⟶ zeroFiber p := sourceComparison fac.i hk ≫ (zeroFiberIsoFullSubcategory p).inv
  have hsZero_cat : SSet.categoricalEquivalences sZero :=
    SSet.categoricalEquivalences.comp_mem _ _
      (innerAnodyne_sourceComparison fac.i hk hi).categoricalEquivalence
      (SSet.categoricalEquivalences.of_isIso _)
  have hsZero_eq : sZero ≫ zeroFiberInclusion p =
      LeftExtensionCylinder.sourceIn (hT.from K) ≫ fac.i := by
    dsimp only [sZero]
    rw [Category.assoc, zeroFiberIsoFullSubcategory_inv_inclusion, sourceComparison_ι fac.i hk]
  -- Lift the source into the comma simplicial set.
  let sqm : CommSq (initial.to I) (initial.to K) πI sZero := ⟨initial.hom_ext _ _⟩
  let : HasLiftingProperty (initial.to K) πI :=
    hπ_rlp _ (inferInstanceAs (Mono (initial.to K)))
  let m : K ⟶ I := sqm.lift
  have hm : m ≫ πI = sZero := sqm.fac_right
  have hm_cat : SSet.categoricalEquivalences m :=
    SSet.categoricalEquivalences.of_postcomp m πI hπ_cat (by rw [hm]; exact hsZero_cat)
  have hCof : IsCofinal m := isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences m).2 hm_cat)
  refine ⟨simplicialJoinBifunctor.map (m ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ zeroFiberCone p G vZ,
    ?_, ?_, (isColimitDiagram_restrict_iff hCof _).1 (hGkan vZ)⟩
  · change simplicialJoinInl K Δ[0] ≫ _ = F
    have hπ : m ≫ linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm vZ) = sZero := hm
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, zeroFiberCone_inl,
      ← Category.assoc m, hπ, ← Category.assoc, hsZero_eq, Category.assoc, hGk,
      β.sourceIn_toCylinder]
  · change simplicialJoinInr K Δ[0] ≫ _ = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, zeroFiberCone_inr,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    congr 1
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i ≫ G).app (op ⦋0⦌) t = _
    rw [hGk, β.targetIn_toCylinder]

/-! ### Strict fibers presented by pullback squares -/

/-- A pullback square over a terminal corner identifies its apex with the strict fiber over the
image of the unique vertex. -/
private theorem exists_iso_fiber_of_isPullback {P X Y Z : SSet.{v}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (hY : IsTerminal Y) (b : Z _⦋0⦌)
    (hb : hY.from (Δ[0] : SSet.{v}) ≫ g = SSet.const b) :
    ∃ ψ : P ⟶ FiberwiseKanMap.Fiber f b, IsIso ψ ∧ ψ ≫ FiberwiseKanMap.fiberIn f b = fst := by
  let e : Y ≅ (Δ[0] : SSet.{v}) := hY.uniqueUpToIso stdSimplex.isTerminalObj₀
  have h' : IsPullback fst (snd ≫ e.hom) f (FiberwiseKanMap.point b) :=
    h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by
      rw [Iso.refl_hom, Category.comp_id]
      change g = e.hom ≫ SSet.const b
      rw [← hb, ← Category.assoc, hY.hom_ext (e.hom ≫ hY.from _) (𝟙 Y),
        Category.id_comp])
  exact ⟨h'.isoPullback.hom, inferInstance, h'.isoPullback_hom_fst⟩

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u + 1, u} := by
  unfold SSet.uliftFunctor
  infer_instance

private instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) SSet.uliftFunctor.{u + 1, u} := by
  unfold SSet.uliftFunctor
  infer_instance

private instance : PreservesLimits SSet.opFunctor.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

/-- The lifted point is terminal. -/
private noncomputable def isTerminal_ulift_point :
    IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})) :=
  stdSimplex.isTerminalObj₀.isTerminalObj _ _

/-- Evaluation of a presheaf through the vertex equivalence of function spaces. -/
private theorem functionSpaceVertexEquiv_symm_presheaves (S : SSet.{u})
    (x : (presheaves S) _⦋0⦌) :
    (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj S.op) spaces.{u}).symm x =
      presheaves.vertexEquiv S x := by
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  exact ((functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)).symm

/-! ### The pointwise limit formula for `π_*` (HTT Remark 6.2.2.10) -/

/-- The vertex of `(U(Cov(C)ᵒᵖ))ᵒᵖ` corresponding to `y`. -/
private abbrev opULiftVertex {X : SSet.{u}} (y : X _⦋0⦌) :
    ((SSet.uliftFunctor.{u + 1, u}).obj X.op).op _⦋0⦌ :=
  opObjEquiv.symm (ULift.up (opObjEquiv.symm y))

private theorem fiber_projectionOpIndexing_iso {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    ∃ ψ : ((SSet.uliftFunctor.{u + 1, u}).obj
        (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y).op).op ⟶
        FiberwiseKanMap.Fiber (projectionOpIndexing J) (opULiftVertex y),
      IsIso ψ ∧ ψ ≫ FiberwiseKanMap.fiberIn (projectionOpIndexing J) (opULiftVertex y) =
        opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map
          (opFunctor.map (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y))) := by
  let π := CoveringSievePlus.projection J
  let h₀ : IsPullback (FiberwiseKanMap.fiberIn π y) (pullback.snd π (FiberwiseKanMap.point y))
      π (FiberwiseKanMap.point y) := IsPullback.of_hasPullback _ _
  have hU := h₀.map (SSet.uliftFunctor.{u + 1, u})
  have hOp : IsPullback
      (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (FiberwiseKanMap.fiberIn π y))))
      (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (pullback.snd π (FiberwiseKanMap.point y)))))
      (projectionOpIndexing J)
      (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (FiberwiseKanMap.point y)))) :=
    hU.of_iso' (uliftOpOpIso _) (uliftOpOpIso _) (uliftOpOpIso _) (uliftOpOpIso _)
      (uliftOpOpIso_naturality _).symm (uliftOpOpIso_naturality _).symm
      (uliftOpOpIso_naturality π).symm (uliftOpOpIso_naturality _).symm
  have hY : IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op).op :=
    isTerminal_ulift_point.ofIso (uliftOpOpIso _).symm
  refine exists_iso_fiber_of_isPullback hOp hY _ ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  change (opObjEquiv.symm (ULift.up (opObjEquiv.symm
    ((covInfinityCat J).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y))) :
      ((SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op).op _⦋0⦌) = _
  rw [SimplexCategory.const_eq_id, op_id]
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- The colimit form, in `spacesᵒᵖ`, of the pointwise formula for `π_*` on a strict fiber. -/
private theorem exists_colimitDiagram_projectionRightExtension_fiberOp {C : SSet.{u}}
    [C.Quasicategory] (J : InfinityGrothendieckTopology C) (F : (presheaves (plusSite J)) _⦋0⦌)
    (y : (covInfinityCat J) _⦋0⦌) :
    letI : spaces.{u}.op.Quasicategory := quasicategory_op
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj
        (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y).op).op ⟶ spaces.{u}.op,
      simplicialRightConeDiagram.app _ ≫ q = opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map
          (opFunctor.map (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y)) ≫
        presheaves.vertexEquiv _ F) ∧
      simplicialRightConePoint.app _ ≫ q = SSet.const (opObjEquiv.symm
        ((presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm y)))) ∧
      IsColimitDiagram q := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let A := (SSet.uliftFunctor.{u + 1, u}).obj (plusSite J).op
  let B := (SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op
  let f : A ⟶ spaces.{u} := presheaves.vertexEquiv _ F
  obtain ⟨H, hsrc, htgt, w, -⟩ := projectionRightExtension_pointwise J f
  let δo := projectionOpIndexing J
  let α : LeftExtension δo (opFunctor.map f) := LeftExtension.cylinderEquiv.symm ⟨H, hsrc⟩
  have hαcyl : α.toCylinder = H := by
    rw [← LeftExtension.cylinderEquiv_apply_val, Equiv.apply_symm_apply]
  have hα : α.IsLeftKan := by
    change IsLeftKanExtensionAlong α.toCylinder
    rw [hαcyl]
    exact ⟨w⟩
  have hδ : IsCocartesianFibration δo := isCocartesianFibration_projectionOpIndexing J
  have hId : IsCocartesianFibration (𝟙 B.op) :=
    (isCocartesianFibration_iff_shared (𝟙 B.op)).2
      (cocartesianFibrations_of_leftFibrations (𝟙 B.op) (leftFibrations.id_mem B.op))
  have hPres : ∀ e, IsCocartesianEdge δo e → IsCocartesianEdge (𝟙 B.op) (e ≫ δo) := fun e _ ↦
    (isCocartesianEdge_iff_shared (𝟙 B.op) (e ≫ δo)).2
      (isCocartesianEdge_of_leftFibrations (𝟙 B.op) (leftFibrations.id_mem B.op) (e ≫ δo))
  let b : B.op _⦋0⦌ := opULiftVertex y
  have hb := (α.isLeftKan_iff_strictFibers (w := Category.comp_id δo) hδ hId hPres).1 hα b
  let β := FiberwiseKanMap.restrictExtension (Category.comp_id δo) b α
  have hT : IsTerminal (FiberwiseKanMap.Fiber (𝟙 B.op) b) :=
    stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 B.op) (FiberwiseKanMap.point b))).symm
  let tMap : (Δ[0] : SSet.{u + 1}) ⟶ FiberwiseKanMap.Fiber (𝟙 B.op) b :=
    pullback.lift (FiberwiseKanMap.point b) (𝟙 _) (by simp)
  let t := SSet.yonedaEquiv tMap
  let : InnerFibration δo := innerFibration_of_isCocartesianFibration hδ
  let : InnerFibration (pullback.snd δo (FiberwiseKanMap.point b)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback δo (FiberwiseKanMap.point b))
      (mem_innerFibrations δo)⟩
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (FiberwiseKanMap.Fiber δo b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd δo (FiberwiseKanMap.point b))
  obtain ⟨q₀, hq₀, hq₀pt, hq₀lim⟩ := exists_colimitDiagram_of_isLeftKan_toTerminal hT β hb t
  obtain ⟨ψ, hψ, hψfst⟩ := fiber_projectionOpIndexing_iso J y
  refine ⟨simplicialJoinBifunctor.map (ψ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ q₀, ?_, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso ψ) q₀).1 hq₀lim⟩
  · change simplicialJoinInl _ Δ[0] ≫ _ = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change ψ ≫ (simplicialRightConeDiagram.app (FiberwiseKanMap.Fiber δo b) ≫ q₀) = _
    rw [hq₀, ← Category.assoc, hψfst, Functor.map_comp]
  · change simplicialJoinInr _ Δ[0] ≫ _ = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    change simplicialRightConePoint.app (FiberwiseKanMap.Fiber δo b) ≫ q₀ = _
    rw [hq₀pt]
    congr 1
    have htgt' : β.target = FiberwiseKanMap.fiberIn (𝟙 B.op) b ≫ α.target :=
      FiberwiseKanMap.restrictExtension_target _ _ _
    have hαt : α.target = LeftExtensionCylinder.targetIn δo ≫ H :=
      LeftExtension.cylinderEquiv_symm_target _
    rw [htgt', hαt, htgt]
    have ht : (FiberwiseKanMap.fiberIn (𝟙 B.op) b).app (op ⦋0⦌) t = b := by
      change (FiberwiseKanMap.fiberIn (𝟙 B.op) b).app (op ⦋0⦌) (SSet.yonedaEquiv tMap) = b
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    have hf : functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (plusSite J).op)
        spaces.{u} f = F := by
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_presheaves]
    have hR : (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op)
        spaces.{u}).symm ((projectionRightExtension J).app (op ⦋0⦌)
          (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (plusSite J).op)
            spaces.{u} f)) =
        presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) F) := by
      rw [hf]
      exact functionSpaceVertexEquiv_symm_presheaves _ _
    rw [NatTrans.comp_app, types_comp_apply, ht]
    erw [hR]
    rfl

/-- The apex of the opposite of a left cone is the apex of the right cone on the opposite. -/
private theorem simplicialLeftConeOpIso_point (K : SSet.{v}) :
    opFunctor.map (simplicialLeftConePoint.app K) ≫ (simplicialLeftConeOpIso K).hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialRightConePoint.app K.op := by
  change opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{v}) K) ≫
      (simplicialJoinOpIso Δ[0] K).hom ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) = _
  rw [← Category.assoc]
  change (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{v}) K) ≫
      (simplicialJoinOpIso Δ[0] K).hom) ≫ _ = _
  rw [simplicialJoinOpIso_inl]
  exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K.op)
    (stdSimplex.opIso ⦋0⦌).hom

/-- A colimit cone in `Dᵒᵖ` over `Kᵒᵖ`, restricted along the opposite of a map whose opposite
is cofinal, gives a limit cone in `D`. -/
private theorem exists_limitDiagram_of_colimitDiagram_op {K L D : SSet.{v}} [D.Quasicategory]
    [D.op.Quasicategory] (g : L ⟶ K) (hg : IsCofinal (opFunctor.map g)) {f : K ⟶ D}
    {x : D _⦋0⦌} (q : simplicialRightCone K.op ⟶ D.op)
    (hq : simplicialRightConeDiagram.app K.op ≫ q = opFunctor.map f)
    (hx : simplicialRightConePoint.app K.op ≫ q = SSet.const (opObjEquiv.symm x))
    (hlim : IsColimitDiagram q) :
    ∃ c : simplicialLeftCone L ⟶ D, simplicialLeftConeDiagram.app L ≫ c = g ≫ f ∧
      simplicialLeftConePoint.app L ≫ c = SSet.const x ∧ IsLimitDiagram c := by
  let q' := simplicialJoinBifunctor.map (opFunctor.map g ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ q
  have hq'lim : IsColimitDiagram q' := (isColimitDiagram_restrict_iff hg q).1 hlim
  let ff : SSet.opFunctor.{v}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let c : simplicialLeftCone L ⟶ D := ff.preimage ((simplicialLeftConeOpIso L).hom ≫ q')
  have hc : opFunctor.map c = (simplicialLeftConeOpIso L).hom ≫ q' := ff.map_preimage _
  refine ⟨c, ?_, ?_, ?_⟩
  · apply ff.map_injective
    change opFunctor.map (simplicialLeftConeDiagram.app L ≫ c) = opFunctor.map (g ≫ f)
    rw [Functor.map_comp, hc, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc,
      Iso.inv_hom_id_assoc]
    change simplicialJoinInl L.op Δ[0] ≫ simplicialJoinBifunctor.map
      (opFunctor.map g ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ q = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change opFunctor.map g ≫ (simplicialRightConeDiagram.app K.op ≫ q) = _
    rw [hq, Functor.map_comp]
  · apply ff.map_injective
    change opFunctor.map (simplicialLeftConePoint.app L ≫ c) =
      opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ D)
    rw [Functor.map_comp, hc, ← Category.assoc, simplicialLeftConeOpIso_point, Category.assoc,
      opFunctor_map_const_vertex]
    congr 1
    change simplicialJoinInr L.op Δ[0] ≫ simplicialJoinBifunctor.map
      (opFunctor.map g ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ q = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact hx
  · rw [isLimitDiagram_iff_isColimitDiagram_opposite, oppositeLimitConeDiagram, hc,
      Iso.inv_hom_id_assoc]
    exact hq'lim

/-- **HTT Remark 6.2.2.10 (pointwise limit formula on the fiber).** For every presheaf
`F ∈ P(C⁺)` and every vertex `y = (C, C⁽⁰⁾_{/C})` of `Cov(C)`, the value `(π_* F)(y)` is the apex
of a limit cone in `spaces` over the restriction of `F` to the strict fiber `π⁻¹{y}`:
`(π_* F)(y) ≃ lim_{x ∈ π⁻¹{y}} F(x)`. -/
theorem exists_limitDiagram_projectionRightExtension_fiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves (plusSite J)) _⦋0⦌)
    (y : (covInfinityCat J) _⦋0⦌) :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj
        (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y).op) ⟶ spaces.{u},
      simplicialLeftConeDiagram.app _ ≫ c = presheaves.vertexEquiv _
        ((restrict (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y)).app
          (op ⦋0⦌) F) ∧
      simplicialLeftConePoint.app _ ≫ c = SSet.const
        ((presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm y))) ∧
      IsLimitDiagram c := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  obtain ⟨q, hq, hpt, hlim⟩ := exists_colimitDiagram_projectionRightExtension_fiberOp J F y
  obtain ⟨c, hc, hcpt, hclim⟩ := exists_limitDiagram_of_colimitDiagram_op (𝟙 _)
    (isCofinal_of_isIso _) q hq hpt hlim
  refine ⟨c, ?_, hcpt, hclim⟩
  rw [hc, Category.id_comp, restrict_vertex]

/-- **HTT Remark 6.2.2.10 (pointwise limit formula).** For every presheaf `F ∈ P(C⁺)` and every
vertex `y = (C, C⁽⁰⁾_{/C})` of `Cov(C)`, the value `(π_* F)(y)` is the apex of a limit cone in
`spaces` over `C′ ↦ F(C′ → C, C⁽⁰⁾_{/C})` on the sieve `C⁽⁰⁾_{/C} ⊆ C_{/C}`:
`(π_* F)(C, C⁽⁰⁾_{/C}) ≃ lim_{C′ ∈ C⁽⁰⁾_{/C}} F(C′ → C, C⁽⁰⁾_{/C})`. The diagram is the restriction
of `F` along the inclusion `C⁽⁰⁾_{/C} ≃ π⁻¹{y} ⊆ C⁺` (`plusFiberComparison`). -/
theorem exists_limitDiagram_projectionRightExtension_sieve {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves (plusSite J)) _⦋0⦌)
    (y : (covInfinityCat J) _⦋0⦌) :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj
        ((coverObjectSieve J y).subcomplex : SSet.{u}).op) ⟶ spaces.{u},
      simplicialLeftConeDiagram.app _ ≫ c = presheaves.vertexEquiv _
        ((restrict (plusFiberComparison J y ≫
          FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y)).app (op ⦋0⦌) F) ∧
      simplicialLeftConePoint.app _ ≫ c = SSet.const
        ((presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm y))) ∧
      IsLimitDiagram c := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  obtain ⟨q, hq, hpt, hlim⟩ := exists_colimitDiagram_projectionRightExtension_fiberOp J F y
  let g := (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (plusFiberComparison J y))
  have hg : SSet.categoricalEquivalences g :=
    categoricalEquivalences_uliftFunctor_map
      ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_plusFiberComparison J y))
  have hgo : IsCofinal (opFunctor.map g) := isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      ((categoricalEquivalences_op_iff g).2 hg))
  obtain ⟨c, hc, hcpt, hclim⟩ := exists_limitDiagram_of_colimitDiagram_op g hgo q hq hpt hlim
  refine ⟨c, ?_, hcpt, hclim⟩
  rw [hc, restrict_vertex, opFunctor.map_comp, Functor.map_comp, Category.assoc]

/-! ### The pointwise colimit formula for `ρ!` (HTT Remark 6.2.2.11) -/

private theorem fiber_forgetIndexing_iso {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    ∃ ψ : (SSet.uliftFunctor.{u + 1, u}).obj (FiberwiseKanMap.Fiber (covForget J) x).op ⟶
        FiberwiseKanMap.Fiber ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (covForget J)))
          (ULift.up (opObjEquiv.symm x) : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌),
      IsIso ψ ∧ ψ ≫ FiberwiseKanMap.fiberIn
          ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (covForget J)))
          (ULift.up (opObjEquiv.symm x) : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌) =
        (SSet.uliftFunctor.{u + 1, u}).map
          (opFunctor.map (FiberwiseKanMap.fiberIn (covForget J) x)) := by
  let ρ := covForget J
  let h₀ : IsPullback (FiberwiseKanMap.fiberIn ρ x) (pullback.snd ρ (FiberwiseKanMap.point x))
      ρ (FiberwiseKanMap.point x) := IsPullback.of_hasPullback _ _
  have hU := (h₀.map SSet.opFunctor.{u}).map (SSet.uliftFunctor.{u + 1, u})
  have hY : IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op) :=
    (stdSimplex.isTerminalObj₀.isTerminalObj SSet.opFunctor.{u} _).isTerminalObj _ _
  refine exists_iso_fiber_of_isPullback hU hY _ ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  change (ULift.up (opObjEquiv.symm (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) = _
  rw [SimplexCategory.const_eq_id, op_id]
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- **HTT Remark 6.2.2.11 (pointwise colimit formula).** For every presheaf `F ∈ P(Cov(C))` and
every vertex `C` of `C`, the value `(ρ! F)(C)` is the apex of a colimit cone in `spaces` over the
restriction of `F` to the opposite `(ρ⁻¹{C})ᵒᵖ` of the strict fiber of `ρ : Cov(C) ⟶ C`, whose
vertices are the covering sieves on `C`: `(ρ! F)(C) ≃ colim_{C⁽⁰⁾_{/C}} F(C, C⁽⁰⁾_{/C})`. -/
theorem exists_colimitDiagram_forgetLeftExtension_fiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves (covInfinityCat J)) _⦋0⦌)
    (x : C _⦋0⦌) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj
        (FiberwiseKanMap.Fiber (covForget J) x).op) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = presheaves.vertexEquiv _
        ((restrict (FiberwiseKanMap.fiberIn (covForget J) x)).app (op ⦋0⦌) F) ∧
      simplicialRightConePoint.app _ ≫ q = SSet.const
        ((presheaves.vertexEquiv _ ((forgetLeftExtension J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm x))) ∧
      IsColimitDiagram q := by
  let A := (SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op
  let B := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let f : A ⟶ spaces.{u} := presheaves.vertexEquiv _ F
  obtain ⟨H, hsrc, htgt, hKan⟩ := forgetLeftExtension_pointwise J f
  let δ : A ⟶ B := (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (covForget J))
  let α : LeftExtension δ f := LeftExtension.cylinderEquiv.symm ⟨H, hsrc⟩
  have hαcyl : α.toCylinder = H := by
    rw [← LeftExtension.cylinderEquiv_apply_val, Equiv.apply_symm_apply]
  have hα : α.IsLeftKan := by
    change IsLeftKanExtensionAlong α.toCylinder
    rw [hαcyl]
    exact hKan
  have hδ : IsCocartesianFibration δ :=
    isCocartesianFibration_ulift
      (isCocartesianFibration_op_of_isCartesian (isCartesianFibration_covForget J))
  have hId : IsCocartesianFibration (𝟙 B) :=
    (isCocartesianFibration_iff_shared (𝟙 B)).2
      (cocartesianFibrations_of_leftFibrations (𝟙 B) (leftFibrations.id_mem B))
  have hPres : ∀ e, IsCocartesianEdge δ e → IsCocartesianEdge (𝟙 B) (e ≫ δ) := fun e _ ↦
    (isCocartesianEdge_iff_shared (𝟙 B) (e ≫ δ)).2
      (isCocartesianEdge_of_leftFibrations (𝟙 B) (leftFibrations.id_mem B) (e ≫ δ))
  let b : B _⦋0⦌ := (ULift.up (opObjEquiv.symm x) : (SSet.uliftFunctor.{u + 1, u}.obj C.op) _⦋0⦌)
  have hb := (α.isLeftKan_iff_strictFibers (w := Category.comp_id δ) hδ hId hPres).1 hα b
  let β := FiberwiseKanMap.restrictExtension (Category.comp_id δ) b α
  have hT : IsTerminal (FiberwiseKanMap.Fiber (𝟙 B) b) :=
    stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 B) (FiberwiseKanMap.point b))).symm
  let tMap : (Δ[0] : SSet.{u + 1}) ⟶ FiberwiseKanMap.Fiber (𝟙 B) b :=
    pullback.lift (FiberwiseKanMap.point b) (𝟙 _) (by simp)
  let t := SSet.yonedaEquiv tMap
  let : InnerFibration δ := innerFibration_of_isCocartesianFibration hδ
  let : InnerFibration (pullback.snd δ (FiberwiseKanMap.point b)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback δ (FiberwiseKanMap.point b))
      (mem_innerFibrations δ)⟩
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (FiberwiseKanMap.Fiber δ b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd δ (FiberwiseKanMap.point b))
  obtain ⟨q₀, hq₀, hq₀pt, hq₀lim⟩ := exists_colimitDiagram_of_isLeftKan_toTerminal hT β hb t
  obtain ⟨ψ, hψ, hψfst⟩ := fiber_forgetIndexing_iso J x
  refine ⟨simplicialJoinBifunctor.map (ψ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ q₀, ?_, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso ψ) q₀).1 hq₀lim⟩
  · change simplicialJoinInl _ Δ[0] ≫ _ = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    change ψ ≫ (simplicialRightConeDiagram.app (FiberwiseKanMap.Fiber δ b) ≫ q₀) = _
    rw [hq₀, ← Category.assoc, hψfst, restrict_vertex]
  · change simplicialJoinInr _ Δ[0] ≫ _ = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    change simplicialRightConePoint.app (FiberwiseKanMap.Fiber δ b) ≫ q₀ = _
    rw [hq₀pt]
    congr 1
    have htgt' : β.target = FiberwiseKanMap.fiberIn (𝟙 B) b ≫ α.target :=
      FiberwiseKanMap.restrictExtension_target _ _ _
    have hαt : α.target = LeftExtensionCylinder.targetIn δ ≫ H :=
      LeftExtension.cylinderEquiv_symm_target _
    rw [htgt', hαt, htgt]
    have ht : (FiberwiseKanMap.fiberIn (𝟙 B) b).app (op ⦋0⦌) t = b := by
      change (FiberwiseKanMap.fiberIn (𝟙 B) b).app (op ⦋0⦌) (SSet.yonedaEquiv tMap) = b
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    have hf : functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op)
        spaces.{u} f = F := by
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_presheaves]
    have hR : (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
        spaces.{u}).symm ((forgetLeftExtension J).app (op ⦋0⦌)
          (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op)
            spaces.{u} f)) =
        presheaves.vertexEquiv _ ((forgetLeftExtension J).app (op ⦋0⦌) F) := by
      rw [hf]
      exact functionSpaceVertexEquiv_symm_presheaves _ _
    rw [NatTrans.comp_app, types_comp_apply, ht]
    erw [hR]

end

end HigherToposTheory
