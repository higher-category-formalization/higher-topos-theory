module

public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
public import HigherToposTheory.Chapter5.YonedaColimitGeneration

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories

/-!
# Small colimits in saturated undercategories

[HTT Lemma 5.5.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=507)
(April 9, 2017, printed p. 489).

The source uses the fat undercategory `C^{c/}`; the statement is for `C_{c/}`, which is equivalent
to it by Proposition 4.2.1.5 (`categoricalEquivalences_fatUndercategoryComparison`).

Let `C` be a quasicategory, `S` a saturated collection of morphisms in `C`
(`IsSaturated.{u, w} S`, HTT Definition 5.5.5.1), and `c : C _⦋0⦌` an object of `C`.
We show that the full subcategory inside `C_{c/}` on arrows in `S`
is closed under `w`-small colimits in `C_{c/}` (`IsSaturated.undercategory_colimit`,
`IsSaturated.undercategoryOfEdges_colimit`,
`IsSaturated.undercategoryFullSubcategory_colimit_range`,
`IsSaturated.isStableUnderSmallColimits_undercategoryEdgeProp`): adjoining the identity
edge of `c` turns any `w`-small diagram `K ⟶ C_{c/}` into a diagram on the weakly
contractible `w`-small shape `Δ[0] ⋆ K`, whose arrow-category colimit lands in `S`
since `S` contains equivalences and is closed under `w`-small colimits in `Fun(Δ[1], C)`.

Moreover, whenever `C` has `w`-small colimits (in particular whenever `C` is
presentable), both `C_{c/}` (`admitsSmallColimits_simplicialUndercategory`) and the
full subcategory on `S` (`IsSaturated.admitsSmallColimits_undercategoryFullSubcategory`)
have all `w`-small colimits, and the inclusion preserves and reflects all `w`-small
colimits (`IsSaturated.isColimitDiagram_undercategoryFullSubcategory_iff`,
`IsSaturated.preservesSmallColimits_undercategoryFullSubcategory_ι`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences (undercategoryEdge undercategoryOfEdges
  mem_undercategoryOfEdges_vertex)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory

universe u w

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "joinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "joinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map

private abbrev Point := (Δ[0] : SSet.{u})
private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev UnderPoint {C : SSet.{u}} (c : C _⦋0⦌) :=
  simplicialUndercategory (SSet.const (X := Point) c)
private abbrev point : Point.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The object property on the homotopy category of `C_{c/}` selecting those arrows
whose underlying edge belongs to `S`. -/
@[expose] def undercategoryEdgeProp {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (c : C _⦋0⦌) :
    ObjectProperty (simplicialUndercategory (SSet.const (X := Δ[0]) c)).HomotopyCategory :=
  fun x ↦ undercategoryEdge (SSet.HomotopyCategory.objEquiv x) ∈ S

/-- The full subcategory inside `C_{c/}` on arrows belonging to `S`, expressed directly
as `fullSubcategory _ (undercategoryEdgeProp S c)`. -/
abbrev undercategoryFullSubcategory {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (c : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) c)).Subcomplex :=
  fullSubcategory _ (undercategoryEdgeProp S c)

@[simp]
theorem mem_undercategoryFullSubcategory_vertex {C : SSet.{u}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {c : C _⦋0⦌}
    (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    x ∈ (undercategoryFullSubcategory S c).obj (op ⦋0⦌) ↔ undercategoryEdge x ∈ S := by
  rw [undercategoryFullSubcategory, mem_fullSubcategory_obj_zero, undercategoryEdgeProp]
  change undercategoryEdge (SSet.HomotopyCategory.objEquiv
    (SSet.HomotopyCategory.objEquiv.symm x)) ∈ S ↔ _
  rw [Equiv.apply_symm_apply]

/-! ### Arrow comparison and left-cone augmentation for `C_{c/}` -/

private abbrev underToArrows {C : SSet.{u}} (c : C _⦋0⦌) :
    UnderPoint c ⟶ (ihom Interval).obj C :=
  (simplicialUndercategoryIsoShared (SSet.const c)).hom ≫
    pointUndercategoryToFixedSourceArrows c ≫ fixedSourceArrowsInclusion c

private theorem underToArrows_source {C : SSet.{u}} (c : C _⦋0⦌) :
    underToArrows c ≫ arrowEndpoint C 0 = SSet.const c := by
  unfold underToArrows fixedSourceArrowsInclusion
  rw [Category.assoc, Category.assoc, pullback.condition]
  simp [SSet.comp_const]

private theorem underToArrows_target {C : SSet.{u}} (c : C _⦋0⦌) :
    underToArrows c ≫ arrowEndpoint C 1 = simplicialUndercategoryProjection (SSet.const c) := by
  change ((simplicialUndercategoryIsoShared (SSet.const c)).hom ≫
    pointUndercategoryToFixedSourceArrows c) ≫ fixedSourceArrowsTarget c = _
  rw [Category.assoc, pointUndercategoryToFixedSourceArrows_target]
  exact simplicialUndercategoryIsoShared_projection _

private theorem underToArrows_edge {C : SSet.{u}} {c : C _⦋0⦌}
    (x : (UnderPoint c) _⦋0⦌) :
    edgeOfArrowVertex ((underToArrows c).app (op ⦋0⦌) x) = undercategoryEdge x := by
  let a : Point ⟶ UnderPoint c := SSet.yonedaEquiv.symm x
  let b := a ≫ (simplicialUndercategoryIsoShared (SSet.const c)).hom
  have hx : SSet.yonedaEquiv (a ≫ underToArrows c) = (underToArrows c).app (op ⦋0⦌) x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ underToArrows c) = _
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← hx]
  unfold edgeOfArrowVertex undercategoryEdge
  rw [Equiv.symm_apply_apply]
  change lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
    uncurry ((b ≫ pointUndercategoryToFixedSourceArrows c) ≫ fixedSourceArrowsInclusion c) = _
  rw [← fixedSourceArrowsHomEquiv_uncurry, pointUndercategoryToFixedSourceArrows_computation,
    ← Category.assoc]
  let e := (simplicialJoinUnderLeftAdjunction Point).homEquiv Point (Under.mk (SSet.const c))
  have ht := simplicialJoinUnderLeft_homEquiv_app_right (e.symm b) (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 Point))
  change ((e (e.symm b)).app (op ⦋0⦌) _).right = _ at ht
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at ht
  have hb : (e.symm b).right = (simplicialUndercategoryVertexEquiv (SSet.const c) x).val := by
    rw [← ht]
    change ((a ≫ (simplicialUndercategoryIsoShared (SSet.const c)).hom).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 Point))).right = _
    have ha : a.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Point)) = x := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    rw [NatTrans.comp_app, comp_apply, ha, simplicialUndercategoryIsoShared_hom_app_right,
      simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryHomEquiv_stdSimplex_right,
      Equiv.apply_symm_apply]
  have h : lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
      cylinderToPrefixPointJoin 0 = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    let iso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    have he : (lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
        cylinderToPrefixPointJoin 0) ≫ iso.hom = 𝟙 _ := by
      change (_ ≫ _) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = _
      rw [Category.assoc, cylinderToPrefixPointJoin_zero_comp_std, lift_fst]
    exact ((Iso.eq_comp_inv iso).2 he).trans (Category.id_comp _)
  change (lift (𝟙 Interval) (stdSimplex.isTerminalObj₀.from Interval) ≫
    cylinderToPrefixPointJoin 0) ≫ (e.symm b).right = _
  rw [hb, h]

private theorem colimit_of_arrowEndpoints {C K : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ (ihom Interval).obj C)
    (h : ∀ i, IsColimitDiagram (q ≫ arrowEndpoint C i)) : IsColimitDiagram q := by
  have he (s : Interval.{u} _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex s C) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    exact h i
  exact (isColimitDiagram_functorSimplicialSet_iff q
    (fun s ↦ ⟨q ≫ evalAtVertex s C, (Category.assoc _ _ _).symm, he s⟩)).2 he

private theorem arrowColimit_of_sliceColimit {C K : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} {q : simplicialRightCone K ⟶ UnderPoint c}
    (hK : IsWeaklyContractible K) (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ underToArrows c) := by
  apply colimit_of_arrowEndpoints
  intro i
  fin_cases i
  · change IsColimitDiagram ((q ≫ underToArrows c) ≫ arrowEndpoint C 0)
    rw [Category.assoc, underToArrows_source, SSet.comp_const]
    exact isColimitDiagram_const_of_isWeaklyContractible hK c
  · change IsColimitDiagram ((q ≫ underToArrows c) ≫ arrowEndpoint C 1)
    rw [Category.assoc, underToArrows_target]
    exact (isColimitDiagram_iff_comp_of_isLeftFibration _
      (isLeftFibration_simplicialUndercategoryProjection _) hK q).1 hq

private abbrev collapsePoints : join Point.{u} Point ⟶ Point :=
  stdSimplex.isTerminalObj₀.from _

private def repeatPoint (T : SSet.{u}) :
    join Point (join Point T) ⟶ join Point T :=
  (simplicialJoinAssociator Point Point T).inv ≫ joinMap (collapsePoints ×ₘ 𝟙 T)

private theorem repeatPoint_left (T : SSet.{u}) :
    joinInl Point (join Point T) ≫ repeatPoint T = joinInl Point T := by
  have h : joinInl Point (join Point T) ≫ (simplicialJoinAssociator Point Point T).inv =
      joinInl Point Point ≫ joinInl (join Point Point) T := by
    symm
    apply (Iso.eq_comp_inv _).2
    rw [Category.assoc, simplicialJoinInl_comp_associator,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
  rw [repeatPoint, ← Category.assoc, h, Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (joinInl Point Point ≫ collapsePoints) (𝟙 Point),
    Category.id_comp]

private theorem repeatPoint_right (T : SSet.{u}) :
    joinInr Point (join Point T) ≫ repeatPoint T = 𝟙 _ := by
  have h : joinInr Point (join Point T) ≫ (simplicialJoinAssociator Point Point T).inv =
      joinMap (joinInr Point Point ×ₘ 𝟙 T) :=
    ((Iso.eq_comp_inv _).2 (simplicialJoinMapInr_comp_associator _ _ _)).symm
  rw [repeatPoint, ← Category.assoc, h, ← Functor.map_comp, prod_comp,
    stdSimplex.isTerminalObj₀.hom_ext (joinInr Point Point ≫ collapsePoints) (𝟙 Point),
    Category.id_comp]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private def addIdentity {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) : join Point T ⟶ UnderPoint c :=
  (simplicialUndercategoryHomEquiv (SSet.const c) _).symm
    ⟨repeatPoint T ≫ (simplicialUndercategoryHomEquiv (SSet.const c) T q).val, by
      change joinInl Point (join Point T) ≫ repeatPoint T ≫ _ = _
      rw [← Category.assoc, repeatPoint_left]
      exact (simplicialUndercategoryHomEquiv (SSet.const c) T q).property⟩

private theorem addIdentity_right {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) : joinInr Point T ≫ addIdentity q = q := by
  apply (simplicialUndercategoryHomEquiv (SSet.const c) T).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, addIdentity, Equiv.apply_symm_apply]
  change joinMap (𝟙 Point ×ₘ joinInr Point T) ≫ repeatPoint T ≫ _ = _
  rw [← Category.assoc]
  suffices hh : joinMap (𝟙 Point ×ₘ joinInr Point T) ≫ repeatPoint T = 𝟙 _ by
    rw [hh, Category.id_comp]
  have h : joinMap (𝟙 Point ×ₘ joinInr Point T) ≫ (simplicialJoinAssociator Point Point T).inv =
      joinMap (joinInl Point Point ×ₘ 𝟙 T) :=
    ((Iso.eq_comp_inv _).2 (simplicialJoinMapInl_comp_associator _ _ _)).symm
  rw [repeatPoint, ← Category.assoc, h, ← CategoryTheory.Functor.map_comp, prod_comp,
    stdSimplex.isTerminalObj₀.hom_ext (joinInl Point Point ≫ collapsePoints) (𝟙 Point),
    Category.id_comp]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem addIdentity_target {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) :
    addIdentity q ≫ simplicialUndercategoryProjection (SSet.const c) =
      (simplicialUndercategoryHomEquiv (SSet.const c) T q).val := by
  rw [simplicialUndercategoryProjection_homEquiv, addIdentity, Equiv.apply_symm_apply]
  change joinInr Point (join Point T) ≫ repeatPoint T ≫ _ = _
  rw [← Category.assoc, repeatPoint_right, Category.id_comp]

private theorem addIdentity_left {C T : SSet.{u}} {c : C _⦋0⦌}
    (q : T ⟶ UnderPoint c) :
    undercategoryEdge ((joinInl Point T ≫ addIdentity q).app (op ⦋0⦌) point) =
      SSet.const c := by
  have hp : SSet.yonedaEquiv (𝟙 Point.{u}) = point :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  have hname : SSet.yonedaEquiv.symm ((joinInl Point T ≫ addIdentity q).app (op ⦋0⦌) point) =
      joinInl Point T ≫ addIdentity q := by
    rw [← hp, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.id_comp]
  unfold undercategoryEdge
  rw [simplicialUndercategoryVertexEquiv_apply_val, hname,
    simplicialUndercategoryHomEquiv_naturality, addIdentity, Equiv.apply_symm_apply]
  change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (joinMap (𝟙 Point ×ₘ joinInl Point T) ≫
    repeatPoint T ≫ (simplicialUndercategoryHomEquiv (SSet.const c) T q).val) = _
  have h : joinMap (𝟙 Point ×ₘ joinInl Point T) ≫
      (simplicialJoinAssociator Point Point T).inv = joinInl (join Point Point) T :=
    ((Iso.eq_comp_inv _).2 (simplicialJoinInl_comp_associator _ _ _)).symm
  have h' : joinMap (𝟙 Point ×ₘ joinInl Point T) ≫ repeatPoint T =
      collapsePoints ≫ joinInl Point T := by
    rw [repeatPoint, ← Category.assoc, h,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
  rw [← Category.assoc (joinMap (𝟙 Point ×ₘ joinInl Point T)), h', Category.assoc collapsePoints]
  change _ ≫ collapsePoints ≫ (simplicialJoinInl _ _ ≫ _) = _
  rw [(simplicialUndercategoryHomEquiv (SSet.const c) T q).property, SSet.comp_const, SSet.comp_const]

private theorem smallTerminalAugmentation {A : SSet.{u}} (h : FunctorToTypes.Small.{w} A)
    (d : AugmentedSimplexCategoryᵒᵖ) :
    Small.{w} ((terminalAugmentation.obj A).obj d) := by
  rcases d with ⟨d⟩
  induction d using WithInitial.rec with
  | star =>
    rw [terminalAugmentation_empty]
    infer_instance
  | of s =>
    rw [terminalAugmentation_obj_of]
    exact h (op s)

private theorem smallStdSimplex (n : ℕ) : FunctorToTypes.Small.{w} (Δ[n] : SSet.{u}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem smallLeftCone {K : SSet.{u}} (hK : FunctorToTypes.Small.{w} K) :
    FunctorToTypes.Small.{w} (join Point K) := by
  intro d
  let (j : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) :
      Small.{w} (simplicialJoinCutTerms Point K d j) := by
    change Small.{w} ((terminalAugmentation.obj Point).obj _ × (terminalAugmentation.obj K).obj _)
    exact @small_prod.{w, u, u} _ _
      (smallTerminalAugmentation (smallStdSimplex 0) _) (smallTerminalAugmentation hK _)
  exact small_of_surjective (simplicialJoinDegreeEquiv Point K d).surjective

private theorem weaklyContractible_leftCone (K : SSet.{u}) :
    IsWeaklyContractible (join Point K) :=
  isWeaklyContractible_of_anodyne_vertex (joinInl Point K)
    (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_simplicialJoinInl_point K))

private theorem apex_assoc (K : SSet.{u}) :
    simplicialRightConePoint.app (join Point K) ≫
      (simplicialJoinAssociator Point K Point).hom =
    simplicialRightConePoint.app K ≫ joinInr Point (simplicialRightCone K) := by
  change joinInr (join Point K) Point ≫ (simplicialJoinAssociator Point K Point).hom =
    joinInr K Point ≫ joinInr Point (join K Point)
  rw [← simplicialJoinMapInr_comp_associator Point K Point, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

/-! ### HTT Lemma 5.5.5.11: closure under small colimits -/

/-- **HTT Lemma 5.5.5.11 (colimit apex):** in the undercategory `C_{c/}`, the apex of any
`w`-small colimit cocone whose base vertices all belong to a saturated class `S` again
belongs to `S`. No ambient colimit or presentability hypothesis on `C` is required. -/
theorem IsSaturated.undercategory_colimit {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hVert : ∀ x : K _⦋0⦌,
      undercategoryEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) :
    undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
  let L := join Point K
  let a := (simplicialJoinAssociator Point K Point).hom
  let q' : simplicialRightCone L ⟶ UnderPoint c := a ≫ addIdentity q
  have hL : IsWeaklyContractible L := weaklyContractible_leftCone K
  have hq' : IsColimitDiagram q' := by
    apply (isColimitDiagram_iff_comp_of_isLeftFibration _
      (isLeftFibration_simplicialUndercategoryProjection _) hL q').2
    change IsColimitDiagram ((a ≫ addIdentity q) ≫ simplicialUndercategoryProjection (SSet.const c))
    rw [Category.assoc, addIdentity_target]
    exact (isColimitDiagram_iff_isColimitDiagram_joinTranspose q).1 hq
  have hRight : simplicialRightConeDiagram.app L ≫ q' =
      joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q := by
    change (joinInl L Point) ≫ (a ≫ addIdentity q) =
      joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q
    rw [← Category.assoc]
    exact congrArg (· ≫ addIdentity q) (simplicialJoinInl_comp_associator Point K Point)
  have hStage (x : L _⦋0⦌) :
      undercategoryEdge ((simplicialRightConeDiagram.app L ≫ q').app (op ⦋0⦌) x) ∈ S := by
    rw [hRight]
    rcases simplicialJoin_vertex_mem_range Point K x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy : y = point := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst y
      have hl : joinInl Point K ≫
          (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q) =
          joinInl Point (simplicialRightCone K) ≫ addIdentity q := by
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
          Category.id_comp]
      change undercategoryEdge ((joinInl Point K ≫
        (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q)).app (op ⦋0⦌)
        point) ∈ S
      rw [hl, addIdentity_left]
      exact hS.equivalence (isEquivalenceEdge_const c)
    · have hr : joinInr Point K ≫
          (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q) =
          simplicialRightConeDiagram.app K ≫ q := by
        rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          Category.assoc, addIdentity_right]
      change undercategoryEdge ((joinInr Point K ≫
        (joinMap (𝟙 Point ×ₘ simplicialRightConeDiagram.app K) ≫ addIdentity q)).app (op ⦋0⦌) y) ∈ S
      rw [hr]
      exact hVert y
  have h := hS.colimit (K := L) (q := q' ≫ underToArrows c) (smallLeftCone hK)
    (arrowColimit_of_sliceColimit hL hq') (fun x ↦ by
      rw [← Category.assoc, NatTrans.comp_app, comp_apply, underToArrows_edge]
      exact hStage x)
  rw [NatTrans.comp_app, comp_apply, underToArrows_edge] at h
  have ha : q'.app (op ⦋0⦌) (simplicialRightConeVertex L) =
      q.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    unfold simplicialRightConeVertex
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    change simplicialRightConePoint.app L ≫ (a ≫ addIdentity q) = _
    rw [← Category.assoc, show simplicialRightConePoint.app L ≫ a = _ from apex_assoc K,
      Category.assoc, addIdentity_right]
  rwa [ha] at h

/-- **HTT Lemma 5.5.5.11 (vertex closure on `undercategoryOfEdges`):** the full subcategory
`undercategoryOfEdges S c ⊆ C_{c/}` contains the apex of every `w`-small ambient colimit
cocone whose base diagram lands in it. -/
theorem IsSaturated.undercategoryOfEdges_colimit {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ undercategoryOfEdges S c) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex K) ∈ (undercategoryOfEdges S c).obj (op ⦋0⦌) := by
  apply (mem_undercategoryOfEdges_vertex _).2
  exact hS.undercategory_colimit hK q hq
    (fun x ↦ (mem_undercategoryOfEdges_vertex _).1 (hBase _ ⟨x, rfl⟩))

/-- **HTT Lemma 5.5.5.11 (range closure on `undercategoryFullSubcategory`):** the entire
colimit cocone `q` factors through `undercategoryFullSubcategory S c`. -/
theorem IsSaturated.undercategoryFullSubcategory_colimit_range {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      undercategoryFullSubcategory S c) :
    Subcomplex.range q ≤ undercategoryFullSubcategory S c := by
  have hApex : undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S :=
    hS.undercategory_colimit hK q hq
      (fun x ↦ (mem_undercategoryFullSubcategory_vertex _).1 (hBase _ ⟨x, rfl⟩))
  apply simplicialJoin_range_le_fullSubcategory _ _ hBase
  apply range_le_fullSubcategory_of_vertices
  intro x
  have hx : x = SSet.yonedaEquiv (𝟙 Point.{u}) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  rw [hx]
  have hVertex :
      ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Point)) =
      (q.app (op ⦋0⦌)) (simplicialRightConeVertex K) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp]
    rfl
  change undercategoryEdge (SSet.HomotopyCategory.objEquiv
    (SSet.HomotopyCategory.mk (((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌))
      (SSet.yonedaEquiv (𝟙 Point))))) ∈ S
  rw [show SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _) = _ from
    Equiv.apply_symm_apply _ _, hVertex]
  exact hApex

/-- **HTT Lemma 5.5.5.11 (stability under small colimits, HTT Definition 5.1.5.7):**
`undercategoryEdgeProp S c` is stable under `w`-small colimits in `C_{c/}`. -/
theorem IsSaturated.isStableUnderSmallColimits_undercategoryEdgeProp {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (c : C _⦋0⦌) :
    IsStableUnderSmallColimits.{w} (undercategoryEdgeProp S c) := by
  intro K hK p q hqp hq
  have hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      undercategoryFullSubcategory S c := by
    rw [hqp]
    intro d y hy
    rcases hy with ⟨z, rfl⟩
    exact (p.app d z).property
  have hRange := hS.undercategoryFullSubcategory_colimit_range hK q hq hBase
  refine ⟨Subcomplex.lift q hRange, ?_, Subcomplex.lift_ι q hRange⟩
  apply (cancel_mono (undercategoryFullSubcategory S c).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hqp]

/-! ### Existence, preservation, and reflection of small colimits in `C_{c/}` and `D` -/

/-- Whenever a quasicategory `C` has `w`-small colimits, every point undercategory
`C_{c/}` has `w`-small colimits. -/
theorem admitsSmallColimits_simplicialUndercategory {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.AdmitsSmallColimits.{w, u}
      (simplicialUndercategory (SSet.const (X := Δ[0]) c)) := by
  intro K hK p
  let f₀ : join Point K ⟶ C := (simplicialUndercategoryHomEquiv (SSet.const c) K p).val
  have hf₀_left : joinInl Point K ≫ f₀ = SSet.const c :=
    (simplicialUndercategoryHomEquiv (SSet.const c) K p).property
  let : FunctorToTypes.Small.{w} (join Point K) := smallLeftCone hK
  obtain ⟨c₀, hc₀_base, hc₀⟩ := hC f₀
  let f : join Point (join K Point) ⟶ C :=
    (simplicialJoinAssociator Point K Point).inv ≫ c₀
  have hf_left : joinInl Point (join K Point) ≫ f = SSet.const c := by
    have hAssoc : joinInl Point (join K Point) ≫
        (simplicialJoinAssociator Point K Point).inv =
        joinInl Point K ≫ joinInl (join Point K) Point := by
      symm
      apply (Iso.eq_comp_inv _).2
      rw [Category.assoc, simplicialJoinInl_comp_associator,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
    change joinInl Point (join K Point) ≫
      (simplicialJoinAssociator Point K Point).inv ≫ c₀ = SSet.const c
    rw [← Category.assoc, hAssoc, Category.assoc]
    change joinInl Point K ≫ simplicialRightConeDiagram.app (join Point K) ≫ c₀ = SSet.const c
    rw [hc₀_base, hf₀_left]
  let q : join K Point ⟶ UnderPoint c :=
    (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point)).symm ⟨f, hf_left⟩
  have hqp : simplicialRightConeDiagram.app K ≫ q = p := by
    apply (simplicialUndercategoryHomEquiv (SSet.const c) K).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    change joinMap (𝟙 Point ×ₘ joinInl K Point) ≫
      (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val = f₀
    rw [show (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val = f from
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
    have hMap : joinMap (𝟙 Point ×ₘ joinInl K Point) ≫
        (simplicialJoinAssociator Point K Point).inv =
        joinInl (join Point K) Point := by
      symm
      apply (Iso.eq_comp_inv _).2
      exact simplicialJoinInl_comp_associator Point K Point
    change joinMap (𝟙 Point ×ₘ joinInl K Point) ≫
      (simplicialJoinAssociator Point K Point).inv ≫ c₀ = f₀
    rw [← Category.assoc, hMap]
    exact hc₀_base
  have hq : IsColimitDiagram q := by
    apply (isColimitDiagram_iff_isColimitDiagram_joinTranspose q).2
    have hval : (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val = f :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    change IsColimitDiagram ((simplicialJoinAssociator Point K Point).hom ≫
      (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val)
    rw [hval]
    change IsColimitDiagram ((simplicialJoinAssociator Point K Point).hom ≫
      ((simplicialJoinAssociator Point K Point).inv ≫ c₀))
    rw [Iso.hom_inv_id_assoc]
    exact hc₀
  exact ⟨q, hqp, hq⟩

/-- **HTT Lemma 5.5.5.11 (preservation and reflection):** whenever `C` has `w`-small
colimits, a `w`-small cocone in `undercategoryFullSubcategory S c` is a colimit diagram
there precisely when its composite into `C_{c/}` is a colimit diagram. -/
theorem IsSaturated.isColimitDiagram_undercategoryFullSubcategory_iff {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (q : simplicialRightCone K ⟶ (undercategoryFullSubcategory S c : SSet.{u})) :
    IsColimitDiagram (q ≫ (undercategoryFullSubcategory S c).ι) ↔ IsColimitDiagram q := by
  let : (UnderPoint c).Quasicategory := quasicategory_simplicialUndercategory (SSet.const c)
  exact IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff
    (hS.isStableUnderSmallColimits_undercategoryEdgeProp c)
    (admitsSmallColimits_simplicialUndercategory hC c) q

/-- **HTT Lemma 5.5.5.11 (existence of small colimits in `D`):** whenever `C` has
`w`-small colimits (in particular whenever `C` is presentable), the full subcategory
`undercategoryFullSubcategory S c ⊆ C_{c/}` has `w`-small colimits, and each small
diagram has a colimit cone that is simultaneously a colimit in `C_{c/}`. -/
theorem IsSaturated.exists_colimitDiagram_undercategoryFullSubcategory {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (p : K ⟶ (undercategoryFullSubcategory S c : SSet.{u})) :
    ∃ r : simplicialRightCone K ⟶ (undercategoryFullSubcategory S c : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ r = p ∧
      IsColimitDiagram r ∧
      IsColimitDiagram (r ≫ (undercategoryFullSubcategory S c).ι) := by
  obtain ⟨q, hqp, hq⟩ := admitsSmallColimits_simplicialUndercategory hC c
    (p ≫ (undercategoryFullSubcategory S c).ι)
  obtain ⟨r, hrp, hrι⟩ := hS.isStableUnderSmallColimits_undercategoryEdgeProp c p q hqp hq
  have hrAmb : IsColimitDiagram (r ≫ (undercategoryFullSubcategory S c).ι) := hrι.symm ▸ hq
  exact ⟨r, hrp, (hS.isColimitDiagram_undercategoryFullSubcategory_iff hC c r).1 hrAmb, hrAmb⟩

/-- **HTT Lemma 5.5.5.11:** whenever `C` has `w`-small colimits, the full subcategory
`undercategoryFullSubcategory S c` has `w`-small colimits. -/
theorem IsSaturated.admitsSmallColimits_undercategoryFullSubcategory {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.AdmitsSmallColimits.{w, u} (undercategoryFullSubcategory S c : SSet.{u}) :=
  IsStableUnderSmallColimits.admitsSmallColimits
    (hS.isStableUnderSmallColimits_undercategoryEdgeProp c)
    (admitsSmallColimits_simplicialUndercategory hC c)

/-- **HTT Lemma 5.5.5.11 (colimit preservation of the inclusion):** whenever `C` has
`w`-small colimits, the inclusion `undercategoryFullSubcategory S c ⟶ C_{c/}` preserves
all `w`-small colimits. -/
theorem IsSaturated.preservesSmallColimits_undercategoryFullSubcategory_ι {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{w} (undercategoryFullSubcategory S c).ι :=
  let : (UnderPoint c).Quasicategory := quasicategory_simplicialUndercategory (SSet.const c)
  IsStableUnderSmallColimits.preservesSmallColimits_ι
    (hS.isStableUnderSmallColimits_undercategoryEdgeProp c)
    (admitsSmallColimits_simplicialUndercategory hC c)

end

end HigherToposTheory
