module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.ConePrism
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Cylinder comparisons in the opposite undercategory

A cylinder of cones fixed on the whole base and ending at a limit cone determines
the universal comparison of the opposite cocones: after projection it is the class
of the reversed apex edge. An extension over `L ⋆ Δ¹` is an actual undercategory edge.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

local notation "pt" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)
local notation "toPt" => SSet.stdSimplex.isTerminalObj₀.from

/-- Reversal preserves equality of homotopy classes in a quasicategory. -/
theorem homMk_opEdge_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {f g : SSet.Edge x y} (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) :
    let : X.op.Quasicategory := quasicategory_op
    HomotopyCategory.homMk (opEdge f) = HomotopyCategory.homMk (opEdge g) := by
  intro _
  have hs : SourceHomotopic f g := (LeanFormalizations.Quasicategories.homotopic_iff_homMk_eq f g).2 h
  have ht := (sourceHomotopic_iff_targetHomotopic_op f g).1 hs
  exact (LeanFormalizations.Quasicategories.homotopic_iff_homMk_eq _ _).1
    ((targetHomotopic_iff_sourceHomotopic _ _).1 ht)

theorem opEdge_map {X Y : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) (f : X ⟶ Y) :
    ((opEdge e).map (opFunctor.map f)).edge = (opEdge (e.map f)).edge := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of a fixed cone vertex is the vertex of its actual opposite cocone. -/
theorem opposite_fixedConeVertex {K X : SSet.{u}} (p : K ⟶ X)
    (q : simplicialLeftCone K ⟶ X) (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    (simplicialOvercategoryOpIso p).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (fixedConeVertex p q hq)) =
      (simplicialUndercategoryVertexEquiv (opFunctor.map p)).symm
        ⟨oppositeLimitConeDiagram q,
          (simplicialLeftConeOpIso_inv_diagram_assoc K (opFunctor.map q)).trans
            (by rw [← Functor.map_comp, hq])⟩ := by
  subst hq
  apply (simplicialUndercategoryVertexEquiv _).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  let b := simplicialLeftConeDiagram.app K ≫ q
  let g := (simplicialOvercategoryHomEquiv b Δ[0]).symm ⟨q, rfl⟩
  let e := simplicialOvercategoryOpIso b
  have hy : SSet.yonedaEquiv.symm (e.hom.app (op ⦋0⦌) (opObjEquiv.symm (SSet.yonedaEquiv g))) =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map g ≫ e.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
  change (simplicialUndercategoryVertexEquiv (opFunctor.map b)
    (e.hom.app (op ⦋0⦌) (opObjEquiv.symm (SSet.yonedaEquiv g)))).val = _
  rw [simplicialUndercategoryVertexEquiv_apply_val, hy]
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinOpIso Δ[0] K ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (stdSimplex.opIso ⦋0⦌))).inv ≫ opFunctor.map q
  rw [simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryOpIso_homEquiv]
  dsimp only [g, b]
  rw [Equiv.apply_symm_apply]
  rfl

theorem homMk_comp_ofEq {X : SSet.{u}} {x y z x' y' z' : X _⦋0⦌} {f₁ : SSet.Edge x y}
    {f₂ : SSet.Edge y z} {f₃ : SSet.Edge x z}
    (h : HomotopyCategory.homMk f₁ ≫ HomotopyCategory.homMk f₂ = HomotopyCategory.homMk f₃)
    (hx : x = x') (hy : y = y') (hz : z = z') :
    HomotopyCategory.homMk (f₁.ofEq hx hy) ≫ HomotopyCategory.homMk (f₂.ofEq hy hz) =
      HomotopyCategory.homMk (f₃.ofEq hx hz) := by
  subst hx hy hz
  exact h

theorem homMk_ofEq_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {f g : SSet.Edge x y}
    (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) (hx : x = x') (hy : y = y') :
    HomotopyCategory.homMk (f.ofEq hx hy) = HomotopyCategory.homMk (g.ofEq hx hy) := by
  subst hx hy
  exact h

/-- The cocone vertex of the actual opposite of a cone with fixed base. -/
def oppositeConeVertex {K X : SSet.{u}} (p : K ⟶ X)
    (q : simplicialLeftCone K ⟶ X) (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    (simplicialUndercategory (opFunctor.map p)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv (opFunctor.map p)).symm
    ⟨oppositeLimitConeDiagram q,
      (simplicialLeftConeOpIso_inv_diagram_assoc K (opFunctor.map q)).trans
        (by rw [← Functor.map_comp, hq])⟩

theorem isInfinityColimit_oppositeConeVertex {K X : SSet.{u}} (p : K ⟶ X)
    (q : simplicialLeftCone K ⟶ X) (hq : simplicialLeftConeDiagram.app K ≫ q = p)
    (hLim : IsLimitDiagram q) :
    IsInfinityColimit (opFunctor.map p) (oppositeConeVertex p q hq) := by
  rw [isInfinityColimit_iff_isColimitDiagram, oppositeConeVertex, Equiv.apply_symm_apply]
  exact (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hLim

set_option backward.isDefEq.respectTransparency false in
/-- **Cylinder comparison in the opposite undercategory.** Let `H` be a cylinder of cones
fixed on the whole base `p`, ending at a limit cone. In the actual undercategory of the
opposite diagram, the projected universal comparison from the opposite limit cocone to the
opposite initial cocone is the class of the reversed apex edge of `H`. -/
theorem exists_projectedComparison_eq_apex
    {K X : SSet.{u}} [X.Quasicategory] (p : K ⟶ X)
    (H : (simplicialJoin pt K) ⊗ I ⟶ X)
    (hBase : (simplicialJoinInr pt K ▷ I) ≫ H = fst K I ≫ p)
    (hLim : IsLimitDiagram (coneEndMap (simplicialJoin pt K) 1 ≫ H)) :
    let : X.op.Quasicategory := quasicategory_op
    let c (i : Fin 2) := oppositeConeVertex p (coneEndMap (simplicialJoin pt K) i ≫ H)
      (cylinderEndpoint_base H hBase i)
    let proj := simplicialUndercategoryProjection (opFunctor.map p)
    ∃ f : SSet.Edge (proj.app (op ⦋0⦌) (c 1)) (proj.app (op ⦋0⦌) (c 0)),
      f.edge = opObjEquiv.symm
        (SSet.yonedaEquiv (lift (toPt I ≫ simplicialJoinInl pt K) (𝟙 I) ≫ H)) ∧
      (mapHomotopyCategory proj).map
          (underConeComparison (isInfinityColimit_oppositeConeVertex p _ _ hLim) (c 0)) =
        HomotopyCategory.homMk f := by
  intro _ c proj
  obtain ⟨e, apex, hApex, hCls⟩ := exists_projectedConeEdge_of_fixedBaseCylinder p H hBase
  let over := simplicialOvercategoryProjection p
  let φ := (simplicialOvercategoryOpIso p).hom
  have hv (i : Fin 2) := opposite_fixedConeVertex p (coneEndMap (simplicialJoin pt K) i ≫ H)
    (cylinderEndpoint_base H hBase i)
  let e' : SSet.Edge (c 1) (c 0) := ((opEdge e).map φ).ofEq (hv 1) (hv 0)
  have hComp := projectedConeEdge_eq_of_colimit
    (isInfinityColimit_oppositeConeVertex p _ _ hLim) e'
  have hφ : φ ≫ proj = opFunctor.map over := simplicialOvercategoryOpIso_projection p
  have hEdge : (e'.map proj).edge = (opEdge (e.map over)).edge := by
    change (φ ≫ proj).app (op ⦋1⦌) (opObjEquiv.symm e.edge) = _
    rw [hφ]
    rfl
  let g := opEdge (e.map over)
  have hx : _ = proj.app (op ⦋0⦌) (c 1) :=
    g.src_eq.symm.trans ((congrArg _ hEdge).symm.trans (e'.map proj).src_eq)
  have hy : _ = proj.app (op ⦋0⦌) (c 0) :=
    g.tgt_eq.symm.trans ((congrArg _ hEdge).symm.trans (e'.map proj).tgt_eq)
  refine ⟨(opEdge apex).ofEq hx hy, by rw [← hApex]; rfl, ?_⟩
  rw [← hComp]
  have he : e'.map proj = g.ofEq hx hy := SSet.Edge.ext hEdge
  rw [he]
  exact homMk_ofEq_congr (homMk_opEdge_eq hCls) hx hy

set_option backward.isDefEq.respectTransparency false in
theorem joinEndpoint_inl {L : SSet.{u}} (i : Fin 2) :
    simplicialRightConeDiagram.app L ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ coneEndpoint i) =
      simplicialJoinInl L I :=
  (simplicialJoinInl_naturality (𝟙 L) (coneEndpoint i)).trans (Category.id_comp _)

/-- The cocone vertex of an extension over the right cone. -/
@[expose] def coconeVertex {L C : SSet.{u}} (p : L ⟶ C) (q : simplicialRightCone L ⟶ C)
    (hq : simplicialRightConeDiagram.app L ≫ q = p) : (simplicialUndercategory p) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩

set_option backward.isDefEq.respectTransparency false in
theorem joinEndpoint_base {L C : SSet.{u}} {p : L ⟶ C} {G : simplicialJoin L I ⟶ C}
    (hG : simplicialJoinInl L I ≫ G = p) (i : Fin 2) :
    simplicialRightConeDiagram.app L ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ coneEndpoint i) ≫ G =
      p := by
  rw [← Category.assoc, joinEndpoint_inl, hG]

set_option backward.isDefEq.respectTransparency false in
/-- An extension over `L ⋆ Δ¹` of a fixed diagram is an actual edge of the undercategory
between its two endpoint cocones. Its projection is the restriction to `Δ¹`. -/
theorem exists_underEdge_of_joinInterval {L C : SSet.{u}} (p : L ⟶ C)
    (G : simplicialJoin L I ⟶ C) (hG : simplicialJoinInl L I ≫ G = p) :
    ∃ E : SSet.Edge (coconeVertex p _ (joinEndpoint_base hG 0))
        (coconeVertex p _ (joinEndpoint_base hG 1)),
      (E.map (simplicialUndercategoryProjection p)).edge =
        SSet.yonedaEquiv (simplicialJoinInr L I ≫ G) := by
  let g := (simplicialUndercategoryHomEquiv p I).symm ⟨G, hG⟩
  have hv (i : Fin 2) : SSet.yonedaEquiv (coneEndpoint i ≫ g) =
      coconeVertex p _ (joinEndpoint_base hG i) := by
    rw [coconeVertex, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv p pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv g) ?_ ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      SSet.stdSimplex.δ_one_eq_const]
    exact (Equiv.eq_symm_apply _).2 (hv 0)
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      SSet.stdSimplex.δ_zero_eq_const]
    exact (Equiv.eq_symm_apply _).2 (hv 1)
  · change (simplicialUndercategoryProjection p).app (op ⦋1⦌) (SSet.yonedaEquiv g) = _
    rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]

end
end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
