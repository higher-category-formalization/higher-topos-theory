module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NestedCone
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.SpanLeg
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitComparison
import HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.UndercategoryVertexChange

/-!
# The two edges of a span comparison

For the comparison data of `exists_spanComparison_of_suppliedColimit`, the right leg of
the pushout span and the edge from the prior vertex to the apex of the pushout cocone are
projections of actual undercategory edges. The first goes from the boundary cocone to the
restricted face cocone, the second from the prior cocone to the restricted whole cocone.
Both therefore represent the universal comparisons of those literal cocones.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.DiagramDecomposition
open MonoidalCategory
open scoped CategoryTheory.Prod Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

local notation "pt" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)

@[reassoc]
theorem rightConeDiagram_restrictRightCone {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialRightConeDiagram.app A ≫ restrictRightCone f =
      f ≫ simplicialRightConeDiagram.app B :=
  simplicialJoinInl_naturality f (𝟙 pt)

theorem coconeVertex_congr {L C : SSet.{u}} {p : L ⟶ C} {q q' : simplicialRightCone L ⟶ C}
    (hq : simplicialRightConeDiagram.app L ≫ q = p) (h : q = q') :
    coconeVertex p q hq = coconeVertex p q' (h ▸ hq) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The right leg of the span is the projection of an actual edge from the boundary
cocone to the restriction of the face cocone, both under the boundary diagram. -/
theorem exists_underEdge_spanRightLeg
    {L₀ K' L K C : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j) (p : K ⟶ C) (r : decompositionSSet (spanDiagram h) ⟶ C)
    (boundary : simplicialRightCone L₀ ⟶ C)
    (hBoundary : simplicialRightConeDiagram.app L₀ ≫ boundary = (a ≫ j) ≫ p)
    (face : simplicialRightCone L ⟶ C)
    (hFace : simplicialRightConeDiagram.app L ≫ face = b ≫ p)
    (hm : coneMap (spanDiagram h) .mid ≫ r = boundary)
    (hf : coneMap (spanDiagram h) .right ≫ r = face) :
    ∃ E : SSet.Edge (coconeVertex ((a ≫ j) ≫ p) boundary hBoundary)
        (coconeVertex ((a ≫ j) ≫ p) (restrictRightCone u ≫ face) (by
          exact (rightConeDiagram_restrictRightCone_assoc u face).trans (by
            rw [hFace, ← Category.assoc, h.w, Category.assoc]))),
      (E.map (simplicialUndercategoryProjection ((a ≫ j) ≫ p))).edge =
        SSet.yonedaEquiv (spanRightHornEdge ≫ spanHornInclusion h ≫ r) := by
  let G := spanRightLegShape h ≫ r
  have hG : simplicialJoinInl L₀ I ≫ G = (a ≫ j) ≫ p := by
    rw [← joinEndpoint_inl 0, Category.assoc]
    dsimp only [G]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), spanRightLegShape_zero, hm, hBoundary]
  obtain ⟨E, hE⟩ := exists_underEdge_of_joinInterval _ G hG
  have h₀ : simplicialJoinBifunctor.map (𝟙 L₀ ×ₘ coneEndpoint 0) ≫ G = boundary := by
    dsimp only [G]
    rw [← Category.assoc, spanRightLegShape_zero, hm]
  have h₁ : simplicialJoinBifunctor.map (𝟙 L₀ ×ₘ coneEndpoint 1) ≫ G =
      restrictRightCone u ≫ face := by
    dsimp only [G]
    rw [← Category.assoc, spanRightLegShape_one, Category.assoc, hf]
  refine ⟨E.ofEq (coconeVertex_congr _ h₀) (coconeVertex_congr _ h₁), ?_⟩
  change (E.map _).edge = _
  rw [hE]
  dsimp only [G]
  rw [← Category.assoc, spanRightLegShape_edge, Category.assoc]

@[reassoc]
theorem restrictRightCone_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    restrictRightCone f ≫ restrictRightCone g = restrictRightCone (f ≫ g) := by
  rw [restrictRightCone, restrictRightCone, restrictRightCone]
  exact (simplicialJoinBifunctor.map_comp (f ×ₘ 𝟙 pt) (g ×ₘ 𝟙 pt)).symm.trans
    (by rw [prod_comp, Category.comp_id])

theorem simplicialJoinInr_coneMap {K : SSet.{u}} {J : Type u} [SmallCategory J]
    (F : J ⥤ Over K) (i : J) :
    simplicialJoinInr (F.obj i).left pt ≫ coneMap F i = SSet.const (vertex F i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact coneMap_vertex F i

set_option backward.isDefEq.respectTransparency false in
/-- The edge from the prior vertex to the apex of the pushout cocone is the projection of
an actual edge from the prior cocone to the restriction of the whole cocone, both under
the prior diagram. -/
theorem exists_underEdge_spanApex
    {L₀ K' L K C : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j) (p : K ⟶ C) (r : decompositionSSet (spanDiagram h) ⟶ C)
    (cone : simplicialRightCone (decompositionSSet (spanDiagram h)) ⟶ C)
    (total : simplicialRightCone K ⟶ C)
    (hTotal : simplicialRightConeDiagram.app K ≫ total = p)
    (prior : simplicialRightCone K' ⟶ C)
    (hPrior : simplicialRightConeDiagram.app K' ≫ prior = j ≫ p)
    (hl : coneMap (spanDiagram h) .left ≫ r = prior)
    (hCone : simplicialRightConeDiagram.app _ ≫ cone = r)
    (hWhole : restrictRightCone (prefixInclusion (spanDiagram h)) ≫ cone = total) :
    ∃ E : SSet.Edge (coconeVertex (j ≫ p) prior hPrior)
        (coconeVertex (j ≫ p) (restrictRightCone j ≫ total)
          ((rightConeDiagram_restrictRightCone_assoc j total).trans (by rw [hTotal]))),
      (E.map (simplicialUndercategoryProjection (j ≫ p))).edge =
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          restrictRightCone (coneEndpoint 1 ≫ spanLeftHornEdge) ≫
            restrictRightCone (spanHornInclusion h) ≫ cone) := by
  let G := nestedCoconeShape K' ≫ restrictRightCone (coneMap (spanDiagram h) .left) ≫ cone
  have h₀ : simplicialJoinBifunctor.map (𝟙 K' ×ₘ coneEndpoint 0) ≫ G = prior := by
    dsimp only [G]
    rw [← Category.assoc, nestedCoconeShape_zero]
    exact (rightConeDiagram_restrictRightCone_assoc _ cone).trans (by rw [hCone, hl])
  have h₁ : simplicialJoinBifunctor.map (𝟙 K' ×ₘ coneEndpoint 1) ≫ G =
      restrictRightCone j ≫ total := by
    dsimp only [G]
    rw [← Category.assoc, nestedCoconeShape_one, restrictRightCone_comp_assoc]
    have hc := simplicialRightConeDiagram_coneMap (spanDiagram h) .left
    change restrictRightCone (simplicialRightConeDiagram.app ((spanDiagram h).obj .left).left ≫
      coneMap (spanDiagram h) .left) ≫ cone = _
    rw [hc]
    change restrictRightCone (j ≫ prefixInclusion (spanDiagram h)) ≫ cone = _
    rw [← restrictRightCone_comp_assoc, hWhole]
  have hG : simplicialJoinInl K' I ≫ G = j ≫ p := by
    rw [← joinEndpoint_inl 0, Category.assoc, h₀, hPrior]
  obtain ⟨E, hE⟩ := exists_underEdge_of_joinInterval _ G hG
  refine ⟨E.ofEq (coconeVertex_congr _ h₀) (coconeVertex_congr _ h₁), ?_⟩
  change (E.map _).edge = _
  rw [hE]
  congr 1
  dsimp only [G]
  rw [← Category.assoc, simplicialJoinInr_nestedCoconeShape, Category.assoc,
    restrictRightCone_comp_assoc, restrictRightCone_comp_assoc, Category.assoc,
    coneEndpoint_one_spanLeftHornEdge]
  change _ ≫ restrictRightCone (simplicialJoinInr ((spanDiagram h).obj .left).left pt ≫
    coneMap (spanDiagram h) .left) ≫ cone = _
  rw [simplicialJoinInr_coneMap]

/-! ### Edges of undercategories between literal cocones -/

/-- The apex vertex of a literal cocone. -/
abbrev coneApex {L C : SSet.{u}} (q : simplicialRightCone L ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInr L pt ≫ q)

set_option backward.isDefEq.respectTransparency false in
theorem projection_coconeVertex {L C : SSet.{u}} (p : L ⟶ C) (q : simplicialRightCone L ⟶ C)
    (hq : simplicialRightConeDiagram.app L ≫ q = p) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌) (coconeVertex p q hq) = coneApex q := by
  rw [coconeVertex, simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
    simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem coneApex_restrict {A L C : SSet.{u}} (i : A ⟶ L) (q : simplicialRightCone L ⟶ C) :
    coneApex (restrictRightCone i ≫ q) = coneApex q := by
  rw [coneApex, coneApex, ← Category.assoc]
  congr 2
  exact (simplicialJoinInr_naturality i (𝟙 pt)).trans (Category.id_comp _)

/-- An actual undercategory edge between two literal cocones whose projection is the
simplex `s`. -/
@[expose] def HasUnderEdge {L C : SSet.{u}} (p : L ⟶ C) (qa qb : simplicialRightCone L ⟶ C)
    (ha : simplicialRightConeDiagram.app L ≫ qa = p)
    (hb : simplicialRightConeDiagram.app L ≫ qb = p) (s : C _⦋1⦌) : Prop :=
  ∃ E : SSet.Edge (coconeVertex p qa ha) (coconeVertex p qb hb),
    (E.map (simplicialUndercategoryProjection p)).edge = s

theorem hasUnderEdge_congr {L C : SSet.{u}} {p p' : L ⟶ C} {qa qa' qb qb' : simplicialRightCone L ⟶ C}
    {ha : simplicialRightConeDiagram.app L ≫ qa = p}
    {hb : simplicialRightConeDiagram.app L ≫ qb = p} {s : C _⦋1⦌}
    (h : HasUnderEdge p qa qb ha hb s) (hp : p = p') (hqa : qa = qa') (hqb : qb = qb') :
    HasUnderEdge p' qa' qb' (hp ▸ hqa ▸ ha) (hp ▸ hqb ▸ hb) s := by
  subst hp hqa hqb
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the diagram along any map of shapes retains an undercategory edge and its
projection. -/
theorem HasUnderEdge.restrict {A L C : SSet.{u}} {p : L ⟶ C} {qa qb : simplicialRightCone L ⟶ C}
    {ha : simplicialRightConeDiagram.app L ≫ qa = p}
    {hb : simplicialRightConeDiagram.app L ≫ qb = p} {s : C _⦋1⦌}
    (h : HasUnderEdge p qa qb ha hb s) (i : A ⟶ L) :
    HasUnderEdge (i ≫ p) (restrictRightCone i ≫ qa) (restrictRightCone i ≫ qb)
      ((rightConeDiagram_restrictRightCone_assoc i qa).trans (by rw [ha]))
      ((rightConeDiagram_restrictRightCone_assoc i qb).trans (by rw [hb])) s := by
  obtain ⟨E, hE⟩ := h
  let c := simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 C) (by rw [Category.comp_id])
  have hv (q : simplicialRightCone L ⟶ C) (hq : simplicialRightConeDiagram.app L ≫ q = p) :
      c.app (op ⦋0⦌) (coconeVertex p q hq) = coconeVertex (i ≫ p) (restrictRightCone i ≫ q)
        ((rightConeDiagram_restrictRightCone_assoc i q).trans (by rw [hq])) := by
    apply (simplicialUndercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_change, coconeVertex, coconeVertex,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]
  refine ⟨(E.map c).ofEq (hv qa ha) (hv qb hb), ?_⟩
  change ((c ≫ simplicialUndercategoryProjection (i ≫ p)).app (op ⦋1⦌) E.edge) = s
  rw [simplicialUndercategoryChange_projection, Category.comp_id]
  exact hE

/-- From a colimit cocone, any two undercategory edges to the same cocone project to
homotopic edges of the original quasicategory. -/
theorem HasUnderEdge.homMk_eq {L C : SSet.{u}} [C.Quasicategory] {p : L ⟶ C}
    {qa qb : simplicialRightCone L ⟶ C}
    {ha : simplicialRightConeDiagram.app L ≫ qa = p}
    {hb : simplicialRightConeDiagram.app L ≫ qb = p} {s s' : C _⦋1⦌}
    (hc : IsColimitDiagram qa) (h : HasUnderEdge p qa qb ha hb s)
    (h' : HasUnderEdge p qa qb ha hb s') :
    ∃ f f' : SSet.Edge (coneApex qa) (coneApex qb), f.edge = s ∧ f'.edge = s' ∧
      HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨E', hE'⟩ := h'
  have hi : IsInfinityColimit p (coconeVertex p qa ha) := by
    rw [isInfinityColimit_iff_isColimitDiagram, coconeVertex, Equiv.apply_symm_apply]
    exact hc
  have h₁ := projectedConeEdge_eq_of_colimit hi E
  have h₂ := projectedConeEdge_eq_of_colimit hi E'
  have hx := projection_coconeVertex p qa ha
  have hy := projection_coconeVertex p qb hb
  refine ⟨(E.map _).ofEq hx hy, (E'.map _).ofEq hx hy, hE, hE', ?_⟩
  exact homMk_ofEq_congr (h₁.trans h₂.symm) hx hy

set_option backward.isDefEq.respectTransparency false in
/-- Undercategory edges compose across a restriction of shapes. The projections of the
three edges bound an actual triangle of the original quasicategory. -/
theorem HasUnderEdge.comp {A L C : SSet.{u}} [C.Quasicategory] (i : A ⟶ L) {q : L ⟶ C}
    {qa : simplicialRightCone A ⟶ C} {qb qc : simplicialRightCone L ⟶ C}
    {ha : simplicialRightConeDiagram.app A ≫ qa = i ≫ q}
    {hb : simplicialRightConeDiagram.app L ≫ qb = q}
    {hc : simplicialRightConeDiagram.app L ≫ qc = q} {s₁ s₂ : C _⦋1⦌}
    (h₁ : HasUnderEdge (i ≫ q) qa (restrictRightCone i ≫ qb) ha
      ((rightConeDiagram_restrictRightCone_assoc i qb).trans (by rw [hb])) s₁)
    (h₂ : HasUnderEdge q qb qc hb hc s₂) :
    ∃ s₃ : C _⦋1⦌, HasUnderEdge (i ≫ q) qa (restrictRightCone i ≫ qc) ha
        ((rightConeDiagram_restrictRightCone_assoc i qc).trans (by rw [hc])) s₃ ∧
      ∃ (f₁ : SSet.Edge (coneApex qa) (coneApex qb)) (f₂ : SSet.Edge (coneApex qb) (coneApex qc))
        (f₃ : SSet.Edge (coneApex qa) (coneApex qc)),
        f₁.edge = s₁ ∧ f₂.edge = s₂ ∧ f₃.edge = s₃ ∧
        HomotopyCategory.homMk f₁ ≫ HomotopyCategory.homMk f₂ = HomotopyCategory.homMk f₃ := by
  let : (simplicialUndercategory (i ≫ q)).Quasicategory := quasicategory_simplicialUndercategory _
  obtain ⟨E₁, hE₁⟩ := h₁
  obtain ⟨E₂', hE₂'⟩ := h₂.restrict i
  let E₃ := E₁.comp E₂'
  let σ := (E₁.compStruct E₂').map (simplicialUndercategoryProjection (i ≫ q))
  refine ⟨(E₃.map (simplicialUndercategoryProjection (i ≫ q))).edge, ⟨E₃, rfl⟩, ?_⟩
  have hx := projection_coconeVertex (i ≫ q) qa ha
  have hy := (projection_coconeVertex (i ≫ q) _
    ((rightConeDiagram_restrictRightCone_assoc i qb).trans (by rw [hb]))).trans (coneApex_restrict i qb)
  have hz := (projection_coconeVertex (i ≫ q) _
    ((rightConeDiagram_restrictRightCone_assoc i qc).trans (by rw [hc]))).trans (coneApex_restrict i qc)
  refine ⟨(E₁.map _).ofEq hx hy, (E₂'.map _).ofEq hy hz, (E₃.map _).ofEq hx hz,
    hE₁, hE₂', rfl, ?_⟩
  exact homMk_comp_ofEq (HomotopyCategory.homMk_comp_homMk σ) hx hy hz

theorem oppositeCone_base {K X : SSet.{u}} {p : K ⟶ X}
    {q : simplicialLeftCone K ⟶ X} (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q = opFunctor.map p :=
  (simplicialLeftConeOpIso_inv_diagram_assoc K (opFunctor.map q)).trans
    (by rw [← Functor.map_comp, hq])

set_option backward.isDefEq.respectTransparency false in
/-- A cylinder of cones fixed on the whole base gives an actual edge of the opposite
undercategory from the opposite final cone to the opposite initial cone. Its projection is
homotopic to the reversed apex edge of the cylinder. -/
theorem exists_hasUnderEdge_of_fixedBaseCylinder
    {K X : SSet.{u}} [X.Quasicategory] (p : K ⟶ X)
    (H : (simplicialJoin pt K) ⊗ I ⟶ X)
    (hBase : (simplicialJoinInr pt K ▷ I) ≫ H = CartesianMonoidalCategory.fst K I ≫ p) :
    let : X.op.Quasicategory := quasicategory_op
    let c (i : Fin 2) := coneEndMap (simplicialJoin pt K) i ≫ H
    ∃ s : X.op _⦋1⦌, HasUnderEdge (opFunctor.map p) (oppositeLimitConeDiagram (c 1))
        (oppositeLimitConeDiagram (c 0)) (oppositeCone_base (cylinderEndpoint_base H hBase 1))
        (oppositeCone_base (cylinderEndpoint_base H hBase 0)) s ∧
      ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram (c 1)))
          (coneApex (oppositeLimitConeDiagram (c 0))),
        f.edge = s ∧ f'.edge = opObjEquiv.symm (SSet.yonedaEquiv
          (CartesianMonoidalCategory.lift
            (SSet.stdSimplex.isTerminalObj₀.from I ≫ simplicialJoinInl pt K) (𝟙 I) ≫ H)) ∧
        HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _ c
  obtain ⟨e, apex, hApex, hCls⟩ := exists_projectedConeEdge_of_fixedBaseCylinder p H hBase
  let over := simplicialOvercategoryProjection p
  let proj := simplicialUndercategoryProjection (opFunctor.map p)
  let φ := (simplicialOvercategoryOpIso p).hom
  have hv (i : Fin 2) := opposite_fixedConeVertex p (c i) (cylinderEndpoint_base H hBase i)
  let e' := ((opEdge e).map φ).ofEq (hv 1) (hv 0)
  have hφ : φ ≫ proj = opFunctor.map over := simplicialOvercategoryOpIso_projection p
  have hEdge : (e'.map proj).edge = (opEdge (e.map over)).edge := by
    change (φ ≫ proj).app (op ⦋1⦌) (opObjEquiv.symm e.edge) = _
    rw [hφ]
    rfl
  let g := opEdge (e.map over)
  have hx : _ = proj.app (op ⦋0⦌) (coconeVertex (opFunctor.map p) _
      (oppositeCone_base (cylinderEndpoint_base H hBase 1))) :=
    g.src_eq.symm.trans ((congrArg _ hEdge).symm.trans (e'.map proj).src_eq)
  have hy : _ = proj.app (op ⦋0⦌) (coconeVertex (opFunctor.map p) _
      (oppositeCone_base (cylinderEndpoint_base H hBase 0))) :=
    g.tgt_eq.symm.trans ((congrArg _ hEdge).symm.trans (e'.map proj).tgt_eq)
  have hx' := projection_coconeVertex (opFunctor.map p) _
    (oppositeCone_base (cylinderEndpoint_base H hBase 1))
  have hy' := projection_coconeVertex (opFunctor.map p) _
    (oppositeCone_base (cylinderEndpoint_base H hBase 0))
  refine ⟨(e'.map proj).edge, ⟨e', rfl⟩, (g.ofEq hx hy).ofEq hx' hy',
    ((opEdge apex).ofEq hx hy).ofEq hx' hy', hEdge.symm, by rw [← hApex]; rfl, ?_⟩
  exact homMk_ofEq_congr (homMk_ofEq_congr (homMk_opEdge_eq hCls) hx hy) hx' hy'

end
end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
