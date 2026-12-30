module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeLaw
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter3.MarkedStraighteningNotation
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter1.CoherentTriangleHom

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Terminal shift comparison following
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

On a fixed fiber over a point of the base, `transposedFiberEdge` from the
original classifier `m` is compatible with identities and with composition
(via `transposeLaw` on a triangle over a degenerate base), assembling into
a genuine functor on the homotopy category of the fiber sending each vertex
to its `transposedVertex` and each edge to its `homMk` after endpoint casts.
-/

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison
open AugmentedSimplexCategory (inl')
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection
open SimplicialPresheaf.Correspondence
noncomputable section

private theorem homMk_edge_ofEq {V : SSet.{v}} {x₀ x₁ y₀ y₁ : V _⦋0⦌}
    (d : V.Edge x₀ x₁) (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) :
    homMk (d.ofEq h₀ h₁) =
      eqToHom (congrArg HomotopyCategory.mk h₀.symm) ≫ homMk d ≫
        eqToHom (congrArg HomotopyCategory.mk h₁) := by
  subst h₀ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext rfl)

private theorem homMk_eq_id_of_edge_eq_σ (V : SSet.{v}) {x₀ x₁ y : V _⦋0⦌}
    (d : V.Edge x₀ x₁) (h₀ : y = x₀) (h₁ : x₁ = y)
    (hd : d.edge = V.σ 0 y) :
    eqToHom (congrArg HomotopyCategory.mk h₀) ≫ homMk d ≫
      eqToHom (congrArg HomotopyCategory.mk h₁) =
      𝟙 (HomotopyCategory.mk y) := by
  subst h₀ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hid : d = Edge.id _ := Edge.ext (hd.trans (Edge.id_edge _).symm)
  rw [hid, HomotopyCategory.homMk_id]

private theorem reindexCast {C : Type*} [Category* C]
    {x y a₀ a₁ b₀ b₁ : C} {f : a₀ ⟶ a₁} {g : b₀ ⟶ b₁}
    (hx : x = a₀) (hy : a₁ = y) (h₀ : a₀ = b₀) (h₁ : b₁ = a₁)
    (w : f = eqToHom h₀ ≫ g ≫ eqToHom h₁) :
    eqToHom hx ≫ f ≫ eqToHom hy =
      eqToHom (hx.trans h₀) ≫ g ≫ eqToHom (h₁.trans hy) := by
  subst hx hy h₀ h₁
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using w

private theorem conjugateCast {C : Type*} [Category* C]
    {a b a' b' c d : C} {u : c ⟶ d}
    (ha : a = a') (hb : b = b') (p₁ : a = c) (p₂ : d = b) (q₁ : a' = c) (q₂ : d = b') :
    eqToHom p₁ ≫ u ≫ eqToHom p₂ =
      eqToHom ha ≫ (eqToHom q₁ ≫ u ≫ eqToHom q₂) ≫ eqToHom hb.symm := by
  subst ha hb q₁ q₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem cancelCasts_comp {C : Type*} [Category* C]
    {a₀ a₁ b₀ b₁ c₀ c₁ x₀ x₁ x₂ : C}
    {f : a₀ ⟶ a₁} {g : b₀ ⟶ b₁} {h : c₀ ⟶ c₁}
    (pa₀ : x₀ = a₀) (pa₁ : a₁ = x₁)
    (pb₀ : x₁ = b₀) (pb₁ : b₁ = x₂)
    (pc₀ : x₀ = c₀) (pc₁ : c₁ = x₂)
    (hm : a₁ = b₀) (hl₀ : a₀ = c₀) (hl₁ : c₁ = b₁)
    (w : f ≫ eqToHom hm ≫ g = eqToHom hl₀ ≫ h ≫ eqToHom hl₁) :
    (eqToHom pa₀ ≫ f ≫ eqToHom pa₁) ≫ (eqToHom pb₀ ≫ g ≫ eqToHom pb₁) =
      eqToHom pc₀ ≫ h ≫ eqToHom pc₁ := by
  subst pa₀ pa₁ pb₀ pb₁ pc₀ pc₁
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using w

private theorem pointConst_eq {V : SSet.{v}} {a b : (Δ[0] : SSet.{v}) ⟶ V}
    {x y : V _⦋0⦌} (ha : a = SSet.const x) (hb : b = SSet.const y) (hab : a = b) :
    x = y := by
  have h := ha.symm.trans (hab.trans hb)
  exact (SSet.yonedaEquiv_const x).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const y))

private theorem hom_zero_eq_const {V : SSet.{v}} (s : (Δ[0] : SSet.{v}) ⟶ V) :
    s = SSet.const (SSet.yonedaEquiv s) :=
  (SSet.yonedaEquiv.symm_apply_apply s).symm.trans
    (SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv s))

private theorem comp_hom_zero_eq_const {U V : SSet.{v}} (f : U ⟶ (Δ[0] : SSet.{v}))
    (s : (Δ[0] : SSet.{v}) ⟶ V) :
    f ≫ s = SSet.const (SSet.yonedaEquiv s) :=
  (congrArg (f ≫ ·) (hom_zero_eq_const s)).trans (SSet.comp_const f (SSet.yonedaEquiv s))

private theorem joinedBoundary_cast_constTop {V W : SSet.{v}} (e : V = W)
    {s_sq : Δ[1] ⊗ Δ[1] ⟶ V} {short long right top : Δ[1] ⟶ V}
    (h : JoinedBoundary s_sq short long right top)
    {x₀ x₁ x₂ : W _⦋0⦌}
    (b : W.Edge x₀ x₁) (r : W.Edge x₁ x₂) (l : W.Edge x₀ x₂) (u : W _⦋0⦌)
    (hb : short ≫ eqToHom e = SSet.yonedaEquiv.symm b.edge)
    (hr : right ≫ eqToHom e = SSet.yonedaEquiv.symm r.edge)
    (hl : long ≫ eqToHom e = SSet.yonedaEquiv.symm l.edge)
    (ht : top ≫ eqToHom e = SSet.const u) :
    homMk b ≫ homMk r = homMk l := by
  subst e
  simp only [eqToHom_refl, Category.comp_id] at hb hr hl ht
  have ⟨_, _, hR, hT, _⟩ := h
  rw [sideEdge_eq] at hR hT
  have c₁₁ : stdSimplex.δ (0 : Fin 2) ≫ rowSide (1 : Fin 2) =
      stdSimplex.δ (0 : Fin 2) ≫ colSide (1 : Fin 2) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, rowSide, lift_fst, Category.comp_id,
        Category.assoc, colSide, lift_fst, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · rw [Category.assoc, rowSide, lift_snd, SSet.comp_const,
        Category.assoc, colSide, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const]
  have hr₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm r.edge = SSet.const x₂ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, r.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hu : u = x₂ := pointConst_eq
    ((Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ 0 ≫ ·) (hT.trans ht)).trans
      (SSet.comp_const _ _)))
    ((Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ 0 ≫ ·) (hR.trans hr)).trans hr₀))
    (congrArg (· ≫ s_sq) c₁₁)
  have htop : SSet.yonedaEquiv.symm (Edge.id x₂).edge = top := by
    rw [ht, hu, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1))]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
  have hsq := JoinedBoundary.comp h (b := b) (l := l) (r := r) (a := Edge.id x₂)
    hb.symm hl.symm hr.symm htop
  rw [HomotopyCategory.homMk_id, Category.comp_id] at hsq
  exact hsq

private theorem component_cast {B : SmallSimplicialCategory.{v}}
    {P Q : SimplicialPresheafDiagram B} (η : P ⟶ Q) {u w : B} (h : u = w) :
    eqToHom (congrArg P.presheaf.value h) ≫ SimplicialPresheafDiagram.component η w =
      SimplicialPresheafDiagram.component η u ≫ eqToHom (congrArg Q.presheaf.value h) := by
  subst h
  simp

section GeneralClassifier

variable {Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (p : Z ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)

private theorem pointCollapsedLabel (x : Δ[0] ⟶ Z) (s : Δ[0] ⟶ S) (hx : x ≫ p = s) :
    straighteningLabel p φ (SSet.yonedaEquiv x) =
      straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s) := by
  unfold straighteningLabel
  rw [← SSet.yonedaEquiv_comp, hx, ← SSet.yonedaEquiv_comp, Category.comp_id]

/-- The vertex of the fiber value at `s` given by `transposedVertex` after casting
the base label along `hx : x ≫ p = s`. Kept a `def` rather than an `abbrev` so
downstream types do not repeatedly expand `transposedVertex`. -/
private def transposedFiberVertex (x : Δ[0] ⟶ Z) (s : Δ[0] ⟶ S) (hx : x ≫ p = s) :
    (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))) _⦋0⦌ :=
  SSet.yonedaEquiv (transposedVertex p φ F m x ≫
    eqToHom (congrArg F.presheaf.value (pointCollapsedLabel p φ x s hx)))

private theorem transposedFiberVertex_eq (x : Δ[0] ⟶ Z) (s : Δ[0] ⟶ S) (hx : x ≫ p = s) :
    transposedFiberVertex p φ F m x s hx =
      SSet.yonedaEquiv (transposedVertex p φ F m x ≫
        eqToHom (congrArg F.presheaf.value (pointCollapsedLabel p φ x s hx))) :=
  rfl

private theorem transposedFiberVertex_congr {x x' : Δ[0] ⟶ Z} (s : Δ[0] ⟶ S)
    (hx : x ≫ p = s) (hx' : x' ≫ p = s) (h : x = x') :
    transposedFiberVertex p φ F m x s hx = transposedFiberVertex p φ F m x' s hx' := by
  subst h
  rfl

private theorem edgeFace_over_point {e : Δ[1] ⟶ Z} {s : Δ[0] ⟶ S}
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) (i : Fin 2) :
    (stdSimplex.δ i ≫ e) ≫ p = s := by
  rw [Category.assoc, h, ← Category.assoc,
    show stdSimplex.δ i ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]

private theorem δ_σ_zero_comp {V : SSet.{v}} (i : Fin 2) (x : (Δ[0] : SSet.{v}) ⟶ V) :
    stdSimplex.δ i ≫ stdSimplex.σ 0 ≫ x = x := by
  rw [← Category.assoc,
    show stdSimplex.δ i ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]

private theorem transposedFiberEdge_endpoints (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) :
    SSet.yonedaEquiv (transposedVertex p φ F m (stdSimplex.δ 1 ≫ e) ≫
        eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 1))) =
      transposedFiberVertex p φ F m (stdSimplex.δ 1 ≫ e) s (edgeFace_over_point p h 1) ∧
    SSet.yonedaEquiv (transposedVertex p φ F m (stdSimplex.δ 0 ≫ e) ≫
        eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 0))) =
      transposedFiberVertex p φ F m (stdSimplex.δ 0 ≫ e) s (edgeFace_over_point p h 0) :=
  ⟨rfl, rfl⟩

private def transposedFiberEdgeTyped (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) :
    Edge (transposedFiberVertex p φ F m (stdSimplex.δ 1 ≫ e) s (edgeFace_over_point p h 1))
      (transposedFiberVertex p φ F m (stdSimplex.δ 0 ≫ e) s (edgeFace_over_point p h 0)) :=
  (transposedFiberEdge p φ F m e s h).ofEq
    (transposedFiberEdge_endpoints p φ F m e s h).1
    (transposedFiberEdge_endpoints p φ F m e s h).2

private theorem transposedFiberEdgeTyped_edge (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) :
    (transposedFiberEdgeTyped p φ F m e s h).edge =
      (transposedFiberEdge p φ F m e s h).edge :=
  rfl

private theorem yonedaEquiv_symm_transposedFiberEdgeTyped_ofEq
    (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S) (h : e ≫ p = stdSimplex.σ 0 ≫ s)
    {y₀ y₁ : (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))) _⦋0⦌}
    (h₀ : transposedFiberVertex p φ F m (stdSimplex.δ 1 ≫ e) s (edgeFace_over_point p h 1) = y₀)
    (h₁ : transposedFiberVertex p φ F m (stdSimplex.δ 0 ≫ e) s (edgeFace_over_point p h 0) = y₁) :
    transposedEdge p φ F m e ≫
        eqToHom (congrArg F.presheaf.value (collapsedLabel p φ e s h 1)) =
      SSet.yonedaEquiv.symm ((transposedFiberEdgeTyped p φ F m e s h).ofEq h₀ h₁).edge :=
  (transposedFiberEdge_eq p φ F m e s h).symm.trans
    (congrArg SSet.yonedaEquiv.symm
      ((transposedFiberEdgeTyped_edge p φ F m e s h).symm.trans
        (Edge.ofEq_edge (transposedFiberEdgeTyped p φ F m e s h) h₀ h₁).symm))

private theorem homMk_transposedFiberEdgeTyped (e : Δ[1] ⟶ Z) (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) :
    homMk (transposedFiberEdgeTyped p φ F m e s h) =
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberEdge_endpoints p φ F m e s h).1.symm) ≫
        homMk (transposedFiberEdge p φ F m e s h) ≫
        eqToHom (congrArg HomotopyCategory.mk (transposedFiberEdge_endpoints p φ F m e s h).2) :=
  homMk_edge_ofEq (transposedFiberEdge p φ F m e s h)
    (transposedFiberEdge_endpoints p φ F m e s h).1
    (transposedFiberEdge_endpoints p φ F m e s h).2

private theorem transposedFiberEdgeTyped_congr {e e' : Δ[1] ⟶ Z} (s : Δ[0] ⟶ S)
    (h : e ≫ p = stdSimplex.σ 0 ≫ s) (h' : e' ≫ p = stdSimplex.σ 0 ≫ s) (he : e = e') :
    homMk (transposedFiberEdgeTyped p φ F m e s h) =
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p h 1) (edgeFace_over_point p h' 1)
        (congrArg (stdSimplex.δ 1 ≫ ·) he))) ≫
      homMk (transposedFiberEdgeTyped p φ F m e' s h') ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p h' 0) (edgeFace_over_point p h 0)
        (congrArg (stdSimplex.δ 0 ≫ ·) he.symm))) := by
  subst he
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

attribute [local irreducible] transposedFiberVertex transposedFiberEdgeTyped

set_option backward.isDefEq.respectTransparency false in
private theorem joinedEdge_comp_component_degenerate
    (η : (coherentStraighteningFunctor φ).obj (Over.mk p) ⟶ F) (x : Δ[0] ⟶ Z) :
    straighteningJoinedEdge p φ (stdSimplex.σ 0 ≫ x) ≫
        SimplicialPresheafDiagram.component η
          (straighteningEdgeLabel p φ (stdSimplex.σ 0 ≫ x)) =
      stdSimplex.σ 0 ≫
        (straighteningJoinedVertex p φ x ≫
          SimplicialPresheafDiagram.component η
            (straighteningLabel p φ (SSet.yonedaEquiv x))) ≫
        eqToHom (congrArg F.presheaf.value
          (straighteningEdgeLabel_degenerate p φ x).symm) := by
  refine (congrArg
    (· ≫ SimplicialPresheafDiagram.component η
      (straighteningEdgeLabel p φ (stdSimplex.σ 0 ≫ x)))
    (straighteningJoinedEdge_degenerate p φ x)).trans ?_
  rw [Category.assoc, Category.assoc,
    component_cast η (straighteningEdgeLabel_degenerate p φ x).symm,
    ← Category.assoc (straighteningJoinedVertex p φ x)]

private theorem assoc_eqToHom_trans {C : Type*} [Category* C]
    {X Y W V U : C} (f : X ⟶ Y) (g : Y ⟶ W) (e₁ : W = V) (e₂ : V = U) :
    (f ≫ g ≫ eqToHom e₁) ≫ eqToHom e₂ = f ≫ (g ≫ eqToHom (e₁.trans e₂)) := by
  subst e₁ e₂
  simp only [eqToHom_refl, Category.comp_id]

/-- On a degenerate edge over `s`, `transposedFiberEdge` is the degenerate edge at
the corresponding `transposedVertex`. -/
private theorem transposedFiberEdge_degenerate (x : Δ[0] ⟶ Z) (s : Δ[0] ⟶ S)
    (hx : x ≫ p = s)
    (h : (stdSimplex.σ 0 ≫ x) ≫ p = stdSimplex.σ 0 ≫ s := by rw [Category.assoc, hx]) :
    (transposedFiberEdge p φ F m (stdSimplex.σ 0 ≫ x) s h).edge =
      (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))).σ 0
        (transposedFiberVertex p φ F m x s hx) := by
  have hsymm : SSet.yonedaEquiv.symm
      (transposedFiberEdge p φ F m (stdSimplex.σ 0 ≫ x) s h).edge =
      stdSimplex.σ 0 ≫ (transposedVertex p φ F m x ≫
        eqToHom (congrArg F.presheaf.value (pointCollapsedLabel p φ x s hx))) := by
    refine (transposedFiberEdge_eq p φ F m (stdSimplex.σ 0 ≫ x) s h).trans ?_
    refine (congrArg (· ≫ _)
      (joinedEdge_comp_component_degenerate p φ F
        (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m) x)).trans ?_
    exact assoc_eqToHom_trans (stdSimplex.σ 0) (transposedVertex p φ F m x)
      (congrArg F.presheaf.value (straighteningEdgeLabel_degenerate p φ x).symm)
      (congrArg F.presheaf.value (collapsedLabel p φ (stdSimplex.σ 0 ≫ x) s h 1))
  have h' := congrArg SSet.yonedaEquiv hsymm
  rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp] at h'
  exact h'.trans (congrArg ((F.presheaf.value _).σ 0)
    (transposedFiberVertex_eq p φ F m x s hx).symm)

/-- In the homotopy category of the fiber value, `transposedFiberEdgeTyped` (and hence
`transposedFiberEdge` after casts) sends the degenerate edge at `x` to the identity
morphism at `transposedFiberVertex`. -/
private theorem homMk_transposedFiberEdgeTyped_degenerate (x : Δ[0] ⟶ Z) (s : Δ[0] ⟶ S)
    (hx : x ≫ p = s)
    (h : (stdSimplex.σ 0 ≫ x) ≫ p = stdSimplex.σ 0 ≫ s := by rw [Category.assoc, hx]) :
    eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        hx (edgeFace_over_point p h 1) (δ_σ_zero_comp 1 x).symm)) ≫
      homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.σ 0 ≫ x) s h) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p h 0) hx (δ_σ_zero_comp 0 x))) =
      𝟙 (HomotopyCategory.mk (transposedFiberVertex p φ F m x s hx)) :=
  homMk_eq_id_of_edge_eq_σ
    (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s)))
    (transposedFiberEdgeTyped p φ F m (stdSimplex.σ 0 ≫ x) s h)
    (transposedFiberVertex_congr p φ F m s hx (edgeFace_over_point p h 1) (δ_σ_zero_comp 1 x).symm)
    (transposedFiberVertex_congr p φ F m s (edgeFace_over_point p h 0) hx (δ_σ_zero_comp 0 x))
    ((transposedFiberEdgeTyped_edge p φ F m (stdSimplex.σ 0 ≫ x) s h).trans
      (transposedFiberEdge_degenerate p φ F m x s hx h))

/-- Direct statement of the identity law on `homMk (transposedFiberEdge ...)` after casts. -/
private theorem homMk_transposedFiberEdge_degenerate (x : Δ[0] ⟶ Z) (s : Δ[0] ⟶ S)
    (hx : x ≫ p = s)
    (h : (stdSimplex.σ 0 ≫ x) ≫ p = stdSimplex.σ 0 ≫ s := by rw [Category.assoc, hx]) :
    let ep := transposedFiberEdge_endpoints p φ F m (stdSimplex.σ 0 ≫ x) s h
    eqToHom (congrArg HomotopyCategory.mk
        ((transposedFiberVertex_congr p φ F m s hx (edgeFace_over_point p h 1)
          (δ_σ_zero_comp 1 x).symm).trans ep.1.symm)) ≫
      homMk (transposedFiberEdge p φ F m (stdSimplex.σ 0 ≫ x) s h) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ep.2.trans (transposedFiberVertex_congr p φ F m s (edgeFace_over_point p h 0) hx
          (δ_σ_zero_comp 0 x)))) =
      𝟙 (HomotopyCategory.mk (transposedFiberVertex p φ F m x s hx)) := by
  intro ep
  have hr := reindexCast
    (congrArg HomotopyCategory.mk
      (transposedFiberVertex_congr p φ F m s hx (edgeFace_over_point p h 1)
        (δ_σ_zero_comp 1 x).symm))
    (congrArg HomotopyCategory.mk
      (transposedFiberVertex_congr p φ F m s (edgeFace_over_point p h 0) hx
        (δ_σ_zero_comp 0 x)))
    (congrArg HomotopyCategory.mk ep.1.symm)
    (congrArg HomotopyCategory.mk ep.2)
    (homMk_transposedFiberEdgeTyped p φ F m (stdSimplex.σ 0 ≫ x) s h)
  exact hr.symm.trans (homMk_transposedFiberEdgeTyped_degenerate p φ F m x s hx h)

set_option backward.isDefEq.respectTransparency false in
private theorem translateCollapsedTriangle
    (A₀ : cosimplicialThickening.{v}.obj ⦋2⦌ ⟶ asSCat F.presheaf)
    (D₀ : cosimplicialThickening.{v}.obj ⦋0⦌ ⟶ B)
    (hA : cosimplicialThickening.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫
      D₀ ≫ inclusion F.presheaf = A₀)
    {i j : Fin 3} {x y b : B}
    (hx : A₀.obj (triangleOrdinalVertex i) = old F.presheaf x)
    (hy : A₀.obj (triangleOrdinalVertex j) = old F.presheaf y)
    (ex : x = b) (ey : y = b)
    (g : (Δ[1] : SSet.{v}) ⟶ (triangleOrdinalVertex i ⟶[SSet.{v}] triangleOrdinalVertex j))
    (d : (Δ[1] : SSet.{v}) ⟶ F.presheaf.value y) :
    F.presheaf.translateSimplex (x := x) (y := y) (g ≫ homMap A₀ hx hy) d ≫
      eqToHom (congrArg F.presheaf.value ex) =
      d ≫ eqToHom (congrArg F.presheaf.value ey) := by
  let P := F.presheaf
  let q₂ := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0
  let Q := cosimplicialThickening.{v}.map q₂
  let z₀ : cosimplicialThickening.{v}.obj ⦋0⦌ := ⟨⟨0⟩⟩
  have hx₀ : D₀.obj z₀ = x :=
    Option.some.inj ((congrArg (fun K ↦ K.obj (triangleOrdinalVertex i)) hA).trans hx)
  have hy₀ : D₀.obj z₀ = y :=
    Option.some.inj ((congrArg (fun K ↦ K.obj (triangleOrdinalVertex j)) hA).trans hy)
  revert hx hy ex ey
  cases hx₀
  cases hy₀
  intro hx hy ex ey
  subst b
  have hQ : g ≫ homMap Q (show Q.obj (triangleOrdinalVertex i) = z₀ from rfl)
      (show Q.obj (triangleOrdinalVertex j) = z₀ from rfl) =
      toUnit (Δ[1] : SSet.{v}) ≫ eId SSet.{v} z₀ := by
    apply SSet.yonedaEquiv.injective
    let : Quiver.IsThin (SimplicialThickening.Path z₀.as z₀.as) := inferInstance
    exact nerve.ext_of_isThin (C := SimplicialThickening.Path z₀.as z₀.as) (n := op ⦋1⦌)
      (funext fun _ ↦ Subsingleton.elim _ _)
  have hc := homMap_comp (F := Q) (G := D₀ ≫ inclusion P) (H := A₀) hA
    (show Q.obj (triangleOrdinalVertex i) = z₀ from rfl)
    (show Q.obj (triangleOrdinalVertex j) = z₀ from rfl)
    (show (D₀ ≫ inclusion P).obj z₀ = old P (D₀.obj z₀) from rfl)
    (show (D₀ ≫ inclusion P).obj z₀ = old P (D₀.obj z₀) from rfl)
    hx hy
  rw [← hc, ← Category.assoc, hQ, Category.assoc,
    homMap_eId (D₀ ≫ inclusion P) (show (D₀ ≫ inclusion P).obj z₀ = old P (D₀.obj z₀) from rfl)]
  exact congrArg (fun f : Δ[1] ⟶ P.value (D₀.obj z₀) ↦ f ≫ 𝟙 _)
    (SimplicialPresheaf.translateSimplex_identity (F := P) (x := D₀.obj z₀) d)

private theorem triangleFace_over_point {t : Δ[2] ⟶ Z} {s : Δ[0] ⟶ S}
    (ht : t ≫ p = SSet.const (SSet.yonedaEquiv s)) (i : Fin 3) :
    (stdSimplex.δ i ≫ t) ≫ p = stdSimplex.σ 0 ≫ s :=
  ((Category.assoc _ _ _).trans
    ((congrArg (stdSimplex.δ i ≫ ·) ht).trans (SSet.comp_const _ _))).trans
    (comp_hom_zero_eq_const (stdSimplex.σ 0) s).symm

private theorem triangleVertices_eq (t : Δ[2] ⟶ Z) :
    (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ t =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ t) ∧
    (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ t =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ t) ∧
    (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ t =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ t) (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)
  · rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ t) (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
  · rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ t) (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem collapsedJoinedTriangleActions {t : Δ[2] ⟶ Z} (s : Δ[0] ⟶ S)
    (ht : t ≫ p = SSet.const (SSet.yonedaEquiv s))
    {v w z : B}
    (hb₂ : v = straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))
    (hb₀ : w = straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))
    (a : coherentRealization.obj (Δ[3] : SSet.{v}) ⟶ asSCat F.presheaf)
    (base : coherentRealization.map (stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
      coherentRealization.map (t ≫ p) ≫ φ ≫ inclusion F.presheaf)
    (ax : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a).obj ⟨⊥⟩ = old F.presheaf v)
    (a₁ : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a).obj ⟨ULift.up 1⟩ = old F.presheaf w)
    (a₂ : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a).obj ⟨ULift.up 2⟩ = old F.presheaf z)
    (ay : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a).obj ⟨⊤⟩ = apex F.presheaf)
    (d_right : (Δ[1] : SSet.{v}) ⟶ F.presheaf.value w) :
    let P := F.presheaf
    let b := straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s)
    let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
    (P.translateSimplex (SSet.const ((homMap A ax a₁).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{v})
          (ULift.up 1) bot_le)))) d_right ≫
        eqToHom (congrArg P.value hb₂) =
      d_right ≫ eqToHom (congrArg P.value hb₀)) ∧
    ∃ u_top : (P.value b) _⦋0⦌,
      P.translateSimplex
        (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{v})) (y := .mk (ULift.up 1))
          (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax a₂)
        (SSet.const ((homMap A a₂ ay).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
            (⊤ : SquareOrdinal.{v}) le_top)))) ≫
        eqToHom (congrArg P.value hb₂) = SSet.const u_top := by
  intro P b A
  let j := inl' ⦋2⦌ ⦋0⦌
  let J := cosimplicialThickening.{v}.map j
  let q₂ := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0
  let D₀ : cosimplicialThickening.{v}.obj ⦋0⦌ ⟶ B :=
    coherentRealizationStdSimplexIso.inv.app ⦋0⦌ ≫ coherentRealization.map s ≫ φ
  have htp : t ≫ p = stdSimplex.map q₂ ≫ s :=
    ht.trans (comp_hom_zero_eq_const (stdSimplex.map q₂) s).symm
  have hJA : cosimplicialThickening.map q₂ ≫ D₀ ≫ inclusion P = J ≫ A := by
    symm
    have h₁ : J ≫ A = coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫
        coherentRealization.map (t ≫ p) ≫ φ ≫ inclusion P :=
      (coherentRealizationStdSimplexIso.inv.naturality_assoc j a).trans
        (congrArg (coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫ ·) base)
    have h₂ : coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫
        coherentRealization.map (stdSimplex.map q₂ ≫ s) ≫ φ ≫ inclusion P =
        cosimplicialThickening.map q₂ ≫ D₀ ≫ inclusion P := by
      rw [Functor.map_comp, Category.assoc]
      exact (coherentRealizationStdSimplexIso.inv.naturality_assoc q₂ _).symm.trans
        (by simp only [D₀, Category.assoc])
    exact (h₁.trans (congrArg (fun u ↦ coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫
      coherentRealization.map u ≫ φ ≫ inclusion P) htp)).trans h₂
  have hbz : z = b := by
    have hz₀ : D₀.obj ⟨⟨0⟩⟩ = z :=
      Option.some.inj ((congrArg (fun K ↦ K.obj (triangleOrdinalVertex 2)) hJA).trans a₂)
    have hv₀ : D₀.obj ⟨⟨0⟩⟩ = v :=
      Option.some.inj ((congrArg (fun K ↦ K.obj (triangleOrdinalVertex 0)) hJA).trans ax)
    exact hz₀.symm.trans (hv₀.trans hb₂)
  let c₀' : (triangleOrdinalVertex.{v} 0 ⟶[SSet.{v}] triangleOrdinalVertex 1) _⦋0⦌ :=
    ComposableArrows.mk₀ (thickeningEndpointPath (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩ (by decide))
  have hmor_right : SSet.const (X := (Δ[1] : SSet.{v})) ((homMap A ax a₁).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{v})
        (ULift.up 1) bot_le))) =
      SSet.const (X := (Δ[1] : SSet.{v})) c₀' ≫ homMap (J ≫ A) ax a₁ := by
    have hc₀ : SSet.const (X := (Δ[1] : SSet.{v})) c₀' ≫
        homMap J (rfl : J.obj (triangleOrdinalVertex 0) = ⟨⊥⟩)
          (rfl : J.obj (triangleOrdinalVertex 1) = ⟨ULift.up 1⟩) =
        SSet.const (X := (Δ[1] : SSet.{v}))
          (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{v})
            (ULift.up 1) bot_le)) := by
      rw [SSet.const_comp]
      congr 1
      apply ComposableArrows.ext₀
      apply SimplicialThickening.Path.ext
      change j.toOrderHom.uliftMap '' ({⟨0⟩, ⟨1⟩} : Set (ULift.{v} (Fin 3))) = {⊥, ULift.up 1}
      simp [Set.image_insert_eq]
      rfl
    have hJcomp := homMap_comp (F := J) (G := A) (H := J ≫ A) rfl
      (rfl : J.obj (triangleOrdinalVertex 0) = ⟨⊥⟩)
      (rfl : J.obj (triangleOrdinalVertex 1) = ⟨ULift.up 1⟩) ax a₁ ax a₁
    exact (SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ homMap A ax a₁) hc₀.symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (SSet.const (X := (Δ[1] : SSet.{v})) c₀' ≫ ·) hJcomp)))
  let u_raw := (homMap A a₂ ay).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2) (⊤ : SquareOrdinal.{v}) le_top))
  let g_tri := thickeningTriangleEdge (x := triangleOrdinalVertex.{v} 0)
    (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2) (by decide) (by decide)
  have hmor_top : thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{v}))
      (y := .mk (ULift.up 1)) (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax a₂ =
      g_tri ≫ homMap (J ≫ A) ax a₂ := by
    have hte : g_tri ≫ homMap J (rfl : J.obj (triangleOrdinalVertex 0) = ⟨⊥⟩)
        (rfl : J.obj (triangleOrdinalVertex 2) = ⟨ULift.up 2⟩) =
        thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{v})) (y := .mk (ULift.up 1))
          (z := .mk (ULift.up 2)) bot_le (by decide) := by
      dsimp only [homMap]
      rw [eqToHom_refl, Category.comp_id]
      exact thickeningTriangleEdge_naturality j.toOrderHom.uliftMap (by decide) (by decide)
    have hJcomp := homMap_comp (F := J) (G := A) (H := J ≫ A) rfl
      (rfl : J.obj (triangleOrdinalVertex 0) = ⟨⊥⟩)
      (rfl : J.obj (triangleOrdinalVertex 2) = ⟨ULift.up 2⟩) ax a₂ ax a₂
    exact (congrArg (· ≫ homMap A ax a₂) hte.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (g_tri ≫ ·) hJcomp))
  refine ⟨?_, (eqToHom (congrArg P.value hbz)).app (op ⦋0⦌) u_raw, ?_⟩
  · exact (congrArg (fun g ↦ P.translateSimplex g d_right ≫
      eqToHom (congrArg P.value hb₂)) hmor_right).trans
      (translateCollapsedTriangle F (J ≫ A) D₀ hJA (i := 0) (j := 1) ax a₁ hb₂ hb₀
        (SSet.const c₀') d_right)
  · exact (congrArg (fun g ↦ P.translateSimplex g (SSet.const u_raw) ≫
      eqToHom (congrArg P.value hb₂)) hmor_top).trans
      ((translateCollapsedTriangle F (J ≫ A) D₀ hJA (i := 0) (j := 2) ax a₂ hb₂ hbz
        g_tri (SSet.const u_raw)).trans (SSet.const_comp _ _))

/-- Apply `transposeLaw` to a 2-simplex `t` of `Z` over a degenerate base `s`:
the action of `transposedFiberEdgeTyped` on the three faces of `t` satisfies the
composition law in the homotopy category of the fiber value. -/
private theorem transposedFiberEdgeTyped_comp_of_reads {t : Δ[2] ⟶ Z} (s : Δ[0] ⟶ S)
    (ht : t ≫ p = SSet.const (SSet.yonedaEquiv s))
    (hR : ReadsTransposedTriangle p φ F m t) :
    let he := triangleFace_over_point p ht
    let hv := triangleVertices_eq t
    homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 2) 0) (edgeFace_over_point p (he 0) 1) hv.2.1)) ≫
      homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.δ 0 ≫ t) s (he 0)) =
    eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 2) 1) (edgeFace_over_point p (he 1) 1) hv.1)) ≫
      homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.δ 1 ≫ t) s (he 1)) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 1) 0) (edgeFace_over_point p (he 0) 0) hv.2.2)) := by
  intro he hv
  let P := F.presheaf
  let b := straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s)
  obtain ⟨a, base, z, ax, a₁, a₂, ay, hvl, law⟩ := transposeLaw hR
  have hb₂ : straighteningEdgeLabel p φ (stdSimplex.δ 2 ≫ t) = b :=
    collapsedLabel p φ (stdSimplex.δ 2 ≫ t) s (he 2) 1
  have hb₀ : straighteningEdgeLabel p φ (stdSimplex.δ 0 ≫ t) = b :=
    collapsedLabel p φ (stdSimplex.δ 0 ≫ t) s (he 0) 1
  obtain ⟨hact_right, u_top, htop⟩ := collapsedJoinedTriangleActions p φ F s ht hb₂ hb₀
    a base ax a₁ a₂ ay (transposedEdge p φ F m (stdSimplex.δ 0 ≫ t))
  let d₂ := transposedFiberEdgeTyped p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)
  let d₀ := transposedFiberEdgeTyped p φ F m (stdSimplex.δ 0 ≫ t) s (he 0)
  let d₁ := transposedFiberEdgeTyped p φ F m (stdSimplex.δ 1 ≫ t) s (he 1)
  let c₀ := transposedFiberVertex_congr p φ F m s
    (edgeFace_over_point p (he 1) 1) (edgeFace_over_point p (he 2) 1) hv.1.symm
  let c₁ := transposedFiberVertex_congr p φ F m s
    (edgeFace_over_point p (he 0) 1) (edgeFace_over_point p (he 2) 0) hv.2.1.symm
  let c₂ := transposedFiberVertex_congr p φ F m s
    (edgeFace_over_point p (he 1) 0) (edgeFace_over_point p (he 0) 0) hv.2.2
  have hshort : transposedEdge p φ F m (stdSimplex.δ 2 ≫ t) ≫
      eqToHom (congrArg P.value hb₂) = SSet.yonedaEquiv.symm d₂.edge :=
    (transposedFiberEdge_eq p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)).symm.trans
      (congrArg SSet.yonedaEquiv.symm
        (transposedFiberEdgeTyped_edge p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)).symm)
  have hlong : (transposedEdge p φ F m (stdSimplex.δ 1 ≫ t) ≫
      eqToHom (congrArg P.value hvl)) ≫ eqToHom (congrArg P.value hb₂) =
      SSet.yonedaEquiv.symm (d₁.ofEq c₀ c₂).edge :=
    (Category.assoc _ _ _).trans
      ((congrArg (transposedEdge p φ F m (stdSimplex.δ 1 ≫ t) ≫ ·)
        (eqToHom_trans _ _)).trans
        (yonedaEquiv_symm_transposedFiberEdgeTyped_ofEq p φ F m
          (stdSimplex.δ 1 ≫ t) s (he 1) c₀ c₂))
  have hright := hact_right.trans
    (yonedaEquiv_symm_transposedFiberEdgeTyped_ofEq p φ F m
      (stdSimplex.δ 0 ≫ t) s (he 0) c₁ rfl)
  have hsq := joinedBoundary_cast_constTop (congrArg P.value hb₂) law
    d₂ (d₀.ofEq c₁ rfl) (d₁.ofEq c₀ c₂) u_top hshort hright hlong htop
  have hsq' : homMk d₂ ≫
      (eqToHom (congrArg HomotopyCategory.mk c₁.symm) ≫ homMk d₀ ≫ eqToHom rfl) =
      eqToHom (congrArg HomotopyCategory.mk c₀.symm) ≫ homMk d₁ ≫
        eqToHom (congrArg HomotopyCategory.mk c₂) := by
    refine ((congrArg (homMk d₂ ≫ ·)
      (homMk_edge_ofEq (V := P.value b) d₀ c₁ rfl).symm).trans hsq).trans ?_
    exact homMk_edge_ofEq (V := P.value b) d₁ c₀ c₂
  simpa only [eqToHom_refl, Category.comp_id] using hsq'

/-- Unconditional triangle composition law over a degenerate base, combining
`transposedTriangle` with `transposeLaw`. -/
private theorem transposedFiberEdgeTyped_comp (t : Δ[2] ⟶ Z) (s : Δ[0] ⟶ S)
    (ht : t ≫ p = SSet.const (SSet.yonedaEquiv s)) :
    let he := triangleFace_over_point p ht
    let hv := triangleVertices_eq t
    homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 2) 0) (edgeFace_over_point p (he 0) 1) hv.2.1)) ≫
      homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.δ 0 ≫ t) s (he 0)) =
    eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 2) 1) (edgeFace_over_point p (he 1) 1) hv.1)) ≫
      homMk (transposedFiberEdgeTyped p φ F m (stdSimplex.δ 1 ≫ t) s (he 1)) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 1) 0) (edgeFace_over_point p (he 0) 0) hv.2.2)) :=
  transposedFiberEdgeTyped_comp_of_reads p φ F m s ht (transposedTriangle p φ F m t)

/-- Direct statement of the triangle composition law over a degenerate base in terms of
`homMk (transposedFiberEdge ...)` after endpoint casts. -/
private theorem homMk_transposedFiberEdge_comp (t : Δ[2] ⟶ Z) (s : Δ[0] ⟶ S)
    (ht : t ≫ p = SSet.const (SSet.yonedaEquiv s)) :
    let he := triangleFace_over_point p ht
    let hv := triangleVertices_eq t
    let ep₂ := transposedFiberEdge_endpoints p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)
    let ep₀ := transposedFiberEdge_endpoints p φ F m (stdSimplex.δ 0 ≫ t) s (he 0)
    let ep₁ := transposedFiberEdge_endpoints p φ F m (stdSimplex.δ 1 ≫ t) s (he 1)
    (eqToHom (congrArg HomotopyCategory.mk ep₂.1.symm) ≫
        homMk (transposedFiberEdge p φ F m (stdSimplex.δ 2 ≫ t) s (he 2)) ≫
        eqToHom (congrArg HomotopyCategory.mk ep₂.2)) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 2) 0) (edgeFace_over_point p (he 0) 1) hv.2.1)) ≫
      (eqToHom (congrArg HomotopyCategory.mk ep₀.1.symm) ≫
        homMk (transposedFiberEdge p φ F m (stdSimplex.δ 0 ≫ t) s (he 0)) ≫
        eqToHom (congrArg HomotopyCategory.mk ep₀.2)) =
    eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 2) 1) (edgeFace_over_point p (he 1) 1) hv.1)) ≫
      (eqToHom (congrArg HomotopyCategory.mk ep₁.1.symm) ≫
        homMk (transposedFiberEdge p φ F m (stdSimplex.δ 1 ≫ t) s (he 1)) ≫
        eqToHom (congrArg HomotopyCategory.mk ep₁.2)) ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p (he 1) 0) (edgeFace_over_point p (he 0) 0) hv.2.2)) := by
  intro he hv ep₂ ep₀ ep₁
  have h := transposedFiberEdgeTyped_comp p φ F m t s ht
  dsimp only at h
  rw [homMk_transposedFiberEdgeTyped p φ F m (stdSimplex.δ 2 ≫ t) s (he 2),
    homMk_transposedFiberEdgeTyped p φ F m (stdSimplex.δ 0 ≫ t) s (he 0),
    homMk_transposedFiberEdgeTyped p φ F m (stdSimplex.δ 1 ≫ t) s (he 1)] at h
  exact h

section FixedFiberFunctor

variable (s : Δ[0] ⟶ S) {K : SSet.{v}} (j : K ⟶ Z)

private theorem fiberVertex_over_point
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) (x : K _⦋0⦌) :
    (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) x)) ≫ p = s := by
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hj, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]
  exact (hom_zero_eq_const s).symm

private theorem fiberEdge_over_point
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x y : K _⦋0⦌} (e : K.Edge x y) :
    (SSet.yonedaEquiv.symm (e.map j).edge) ≫ p = stdSimplex.σ 0 ≫ s := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hj, SSet.comp_const]
  exact (comp_hom_zero_eq_const (stdSimplex.σ 0) s).symm

private theorem fiberEdge_endpoints {x y : K _⦋0⦌} (e : K.Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (e.map j).edge =
      SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) x) ∧
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (e.map j).edge =
      SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) y) := by
  constructor
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, (e.map j).src_eq]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, (e.map j).tgt_eq]

private def transposedFiberObj
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) (x : K _⦋0⦌) :
    (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))) _⦋0⦌ :=
  transposedFiberVertex p φ F m (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) x)) s
    (fiberVertex_over_point p s j hj x)

private theorem transposedFiberObj_eq
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) (x : K _⦋0⦌) :
    transposedFiberObj p φ F m s j hj x =
      SSet.yonedaEquiv (transposedVertex p φ F m (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) x)) ≫
        eqToHom (congrArg F.presheaf.value
          (pointCollapsedLabel p φ _ s (fiberVertex_over_point p s j hj x)))) :=
  transposedFiberVertex_eq p φ F m (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) x)) s
    (fiberVertex_over_point p s j hj x)

private def transposedFiberHom
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x y : K _⦋0⦌} (e : K.Edge x y) :
    HomotopyCategory.mk (transposedFiberObj p φ F m s j hj x) ⟶
      HomotopyCategory.mk (transposedFiberObj p φ F m s j hj y) :=
  let he := fiberEdge_over_point p s j hj e
  let ep := fiberEdge_endpoints j e
  eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s j hj x) (edgeFace_over_point p he 1) ep.1.symm)) ≫
    homMk (transposedFiberEdgeTyped p φ F m (SSet.yonedaEquiv.symm (e.map j).edge) s he) ≫
    eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p he 0) (fiberVertex_over_point p s j hj y) ep.2))

private theorem transposedFiberHom_eq_transposedFiberEdge
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x y : K _⦋0⦌} (e : K.Edge x y) :
    let he := fiberEdge_over_point p s j hj e
    let ep := fiberEdge_endpoints j e
    let endpts := transposedFiberEdge_endpoints p φ F m
      (SSet.yonedaEquiv.symm (e.map j).edge) s he
    transposedFiberHom p φ F m s j hj e =
      eqToHom (congrArg HomotopyCategory.mk
        ((transposedFiberVertex_congr p φ F m s (fiberVertex_over_point p s j hj x)
          (edgeFace_over_point p he 1) ep.1.symm).trans endpts.1.symm)) ≫
      homMk (transposedFiberEdge p φ F m (SSet.yonedaEquiv.symm (e.map j).edge) s he) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (endpts.2.trans (transposedFiberVertex_congr p φ F m s
          (edgeFace_over_point p he 0) (fiberVertex_over_point p s j hj y) ep.2))) := by
  intro he ep endpts
  exact reindexCast
    (congrArg HomotopyCategory.mk
      (transposedFiberVertex_congr p φ F m s (fiberVertex_over_point p s j hj x)
        (edgeFace_over_point p he 1) ep.1.symm))
    (congrArg HomotopyCategory.mk
      (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p he 0) (fiberVertex_over_point p s j hj y) ep.2))
    (congrArg HomotopyCategory.mk endpts.1.symm)
    (congrArg HomotopyCategory.mk endpts.2)
    (homMk_transposedFiberEdgeTyped p φ F m (SSet.yonedaEquiv.symm (e.map j).edge) s he)

private theorem transposedFiberHom_congr_edge
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x y : K _⦋0⦌} (e : K.Edge x y)
    (e' : Δ[1] ⟶ Z) (h' : e' ≫ p = stdSimplex.σ 0 ≫ s)
    (heq : SSet.yonedaEquiv.symm (e.map j).edge = e') :
    transposedFiberHom p φ F m s j hj e =
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (fiberVertex_over_point p s j hj x) (edgeFace_over_point p h' 1)
        ((fiberEdge_endpoints j e).1.symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) heq)))) ≫
      homMk (transposedFiberEdgeTyped p φ F m e' s h') ≫
      eqToHom (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
        (edgeFace_over_point p h' 0) (fiberVertex_over_point p s j hj y)
        ((congrArg (stdSimplex.δ 0 ≫ ·) heq.symm).trans (fiberEdge_endpoints j e).2))) := by
  let he := fiberEdge_over_point p s j hj e
  let ep := fiberEdge_endpoints j e
  exact reindexCast
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s j hj x) (edgeFace_over_point p he 1) ep.1.symm))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p he 0) (fiberVertex_over_point p s j hj y) ep.2))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p he 1) (edgeFace_over_point p h' 1)
      (congrArg (stdSimplex.δ 1 ≫ ·) heq)))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p h' 0) (edgeFace_over_point p he 0)
      (congrArg (stdSimplex.δ 0 ≫ ·) heq.symm)))
    (transposedFiberEdgeTyped_congr p φ F m s he h' heq)

private theorem transposedFiberHom_id
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) (x : K _⦋0⦌) :
    transposedFiberHom p φ F m s j hj (.id x) =
      𝟙 (HomotopyCategory.mk (transposedFiberObj p φ F m s j hj x)) := by
  let xZ := SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) x)
  have hxZ : xZ ≫ p = s := fiberVertex_over_point p s j hj x
  have hdeg : (stdSimplex.σ 0 ≫ xZ) ≫ p = stdSimplex.σ 0 ≫ s := by
    rw [Category.assoc, hxZ]
  have heq : SSet.yonedaEquiv.symm ((Edge.id x).map j).edge = stdSimplex.σ 0 ≫ xZ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.map_id, Edge.id_edge, stdSimplex.yonedaEquiv_σ_comp,
      Equiv.apply_symm_apply]
  have hcongr := transposedFiberHom_congr_edge p φ F m s j hj (.id x)
    (stdSimplex.σ 0 ≫ xZ) hdeg heq
  exact hcongr.trans (homMk_transposedFiberEdgeTyped_degenerate p φ F m xZ s hxZ hdeg)

private theorem transposedFiberHom_comp
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x₀ x₁ x₂ : K _⦋0⦌}
    {e₀₁ : K.Edge x₀ x₁} {e₁₂ : K.Edge x₁ x₂} {e₀₂ : K.Edge x₀ x₂}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    transposedFiberHom p φ F m s j hj e₀₁ ≫ transposedFiberHom p φ F m s j hj e₁₂ =
      transposedFiberHom p φ F m s j hj e₀₂ := by
  let t : Δ[2] ⟶ Z := SSet.yonedaEquiv.symm c.simplex ≫ j
  have ht : t ≫ p = SSet.const (SSet.yonedaEquiv s) := by
    dsimp only [t]
    rw [Category.assoc, hj, SSet.comp_const]
  have hd₂ : SSet.yonedaEquiv.symm (e₀₁.map j).edge = stdSimplex.δ 2 ≫ t := by
    dsimp only [t]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, SSet.yonedaEquiv_symm_comp,
      Edge.map_edge]
  have hd₀ : SSet.yonedaEquiv.symm (e₁₂.map j).edge = stdSimplex.δ 0 ≫ t := by
    dsimp only [t]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, SSet.yonedaEquiv_symm_comp,
      Edge.map_edge]
  have hd₁ : SSet.yonedaEquiv.symm (e₀₂.map j).edge = stdSimplex.δ 1 ≫ t := by
    dsimp only [t]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁, SSet.yonedaEquiv_symm_comp,
      Edge.map_edge]
  let he := triangleFace_over_point p ht
  have c₂ := transposedFiberHom_congr_edge p φ F m s j hj e₀₁ (stdSimplex.δ 2 ≫ t) (he 2) hd₂
  have c₀ := transposedFiberHom_congr_edge p φ F m s j hj e₁₂ (stdSimplex.δ 0 ≫ t) (he 0) hd₀
  have c₁ := transposedFiberHom_congr_edge p φ F m s j hj e₀₂ (stdSimplex.δ 1 ≫ t) (he 1) hd₁
  rw [c₂, c₀, c₁]
  have hv := triangleVertices_eq t
  exact cancelCasts_comp
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s j hj x₀) (edgeFace_over_point p (he 2) 1)
      ((fiberEdge_endpoints j e₀₁).1.symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) hd₂))))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (he 2) 0) (fiberVertex_over_point p s j hj x₁)
      ((congrArg (stdSimplex.δ 0 ≫ ·) hd₂.symm).trans (fiberEdge_endpoints j e₀₁).2)))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s j hj x₁) (edgeFace_over_point p (he 0) 1)
      ((fiberEdge_endpoints j e₁₂).1.symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) hd₀))))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (he 0) 0) (fiberVertex_over_point p s j hj x₂)
      ((congrArg (stdSimplex.δ 0 ≫ ·) hd₀.symm).trans (fiberEdge_endpoints j e₁₂).2)))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s j hj x₀) (edgeFace_over_point p (he 1) 1)
      ((fiberEdge_endpoints j e₀₂).1.symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) hd₁))))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (he 1) 0) (fiberVertex_over_point p s j hj x₂)
      ((congrArg (stdSimplex.δ 0 ≫ ·) hd₁.symm).trans (fiberEdge_endpoints j e₀₂).2)))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (he 2) 0) (edgeFace_over_point p (he 0) 1) hv.2.1))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (he 2) 1) (edgeFace_over_point p (he 1) 1) hv.1))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (he 1) 0) (edgeFace_over_point p (he 0) 0) hv.2.2))
    (transposedFiberEdgeTyped_comp p φ F m t s ht)

/-- Genuine functor from the homotopy category of any simplicial set over the base
point `s` into the homotopy category of the fiber value of `F` at `s`, sending each
vertex to its `transposedVertex` and each edge to its `homMk` of `transposedFiberEdge`
after endpoint casts. -/
private def transposedFiberMapFunctor
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) :
    K.HomotopyCategory ⥤
      (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))).HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.lift
    (fun x ↦ HomotopyCategory.mk (transposedFiberObj p φ F m s j hj x))
    (fun e ↦ transposedFiberHom p φ F m s j hj (.ofTruncated e))
    (transposedFiberHom_id p φ F m s j hj)
    (fun c ↦ transposedFiberHom_comp p φ F m s j hj (.ofTruncated c))

private theorem transposedFiberMapFunctor_obj_mk
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) (x : K _⦋0⦌) :
    (transposedFiberMapFunctor p φ F m s j hj).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (transposedFiberObj p φ F m s j hj x) :=
  rfl

private theorem transposedFiberMapFunctor_map_homMk
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x y : K _⦋0⦌} (e : K.Edge x y) :
    (transposedFiberMapFunctor p φ F m s j hj).map (homMk e) =
      transposedFiberHom p φ F m s j hj e := by
  dsimp only [transposedFiberMapFunctor, SSet.HomotopyCategory.homMk]
  apply SSet.Truncated.HomotopyCategory.lift_map_homMk
  intro _ _ _ _ _ _ c
  exact transposedFiberHom_comp p φ F m s j hj (.ofTruncated c)

private theorem mapHomotopyCategory_comp_transposedFiberMapFunctor
    (hj : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {K' : SSet.{v}}
    (g : K' ⟶ K)
    (hgj : (g ≫ j) ≫ p = SSet.const (SSet.yonedaEquiv s) := by
      rw [Category.assoc, hj, SSet.comp_const]) :
    mapHomotopyCategory g ⋙ transposedFiberMapFunctor p φ F m s j hj =
      transposedFiberMapFunctor p φ F m s (g ≫ j) hgj := by
  have hobj (x : K' _⦋0⦌) :
      (mapHomotopyCategory g ⋙ transposedFiberMapFunctor p φ F m s j hj).obj
        (HomotopyCategory.mk x) =
      (transposedFiberMapFunctor p φ F m s (g ≫ j) hgj).obj (HomotopyCategory.mk x) :=
    congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s _ _
      (congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (NatTrans.comp_app g j (op ⦋0⦌)).symm x)))
  refine SSet.Truncated.HomotopyCategory.functor_ext hobj (fun x y t ↦ ?_)
  let e : K'.Edge x y := .ofTruncated t
  change (transposedFiberMapFunctor p φ F m s j hj).map ((mapHomotopyCategory g).map (homMk e)) =
    eqToHom (hobj x) ≫ (transposedFiberMapFunctor p φ F m s (g ≫ j) hgj).map (homMk e) ≫
      eqToHom (hobj y).symm
  have hL : (transposedFiberMapFunctor p φ F m s j hj).map
      ((mapHomotopyCategory g).map (homMk e)) =
      transposedFiberHom p φ F m s j hj (e.map g) :=
    (congrArg (transposedFiberMapFunctor p φ F m s j hj).map
      (mapHomotopyCategory_map_homMk g e)).trans
      (transposedFiberMapFunctor_map_homMk p φ F m s j hj (e.map g))
  have hR : eqToHom (hobj x) ≫ transposedFiberHom p φ F m s (g ≫ j) hgj e ≫
      eqToHom (hobj y).symm =
      eqToHom (hobj x) ≫ (transposedFiberMapFunctor p φ F m s (g ≫ j) hgj).map (homMk e) ≫
      eqToHom (hobj y).symm :=
    congrArg (fun u ↦ eqToHom (hobj x) ≫ u ≫ eqToHom (hobj y).symm)
      (transposedFiberMapFunctor_map_homMk p φ F m s (g ≫ j) hgj e).symm
  have hedge : SSet.yonedaEquiv.symm ((e.map g).map j).edge =
      SSet.yonedaEquiv.symm (e.map (g ≫ j)).edge :=
    congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.comp_app g j (op ⦋1⦌)).symm e.edge)
  have hc := transposedFiberHom_congr_edge p φ F m s j hj (e.map g)
    (SSet.yonedaEquiv.symm (e.map (g ≫ j)).edge)
    (fiberEdge_over_point p s (g ≫ j) hgj e) hedge
  exact hL.trans ((hc.trans (conjugateCast (hobj x) (hobj y)
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s j hj (g.app (op ⦋0⦌) x))
      (edgeFace_over_point p (fiberEdge_over_point p s (g ≫ j) hgj e) 1)
      ((fiberEdge_endpoints j (e.map g)).1.symm.trans (congrArg (stdSimplex.δ 1 ≫ ·) hedge))))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (fiberEdge_over_point p s (g ≫ j) hgj e) 0)
      (fiberVertex_over_point p s j hj (g.app (op ⦋0⦌) y))
      ((congrArg (stdSimplex.δ 0 ≫ ·) hedge.symm).trans (fiberEdge_endpoints j (e.map g)).2)))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (fiberVertex_over_point p s (g ≫ j) hgj x)
      (edgeFace_over_point p (fiberEdge_over_point p s (g ≫ j) hgj e) 1)
      (fiberEdge_endpoints (g ≫ j) e).1.symm))
    (congrArg HomotopyCategory.mk (transposedFiberVertex_congr p φ F m s
      (edgeFace_over_point p (fiberEdge_over_point p s (g ≫ j) hgj e) 0)
      (fiberVertex_over_point p s (g ≫ j) hgj y)
      (fiberEdge_endpoints (g ≫ j) e).2)))).trans hR)

end FixedFiberFunctor

private theorem pullbackFst_over_point (s : Δ[0] ⟶ S) :
    Limits.pullback.fst p s ≫ p = SSet.const (SSet.yonedaEquiv s) :=
  (Limits.pullback.condition).trans (comp_hom_zero_eq_const (Limits.pullback.snd p s) s)

/-- Genuine functor on the homotopy category of the fixed fiber `pullback p s`,
using the original classifier `m`. -/
private def transposedFiberFunctor (s : Δ[0] ⟶ S) :
    (Limits.pullback p s).HomotopyCategory ⥤
      (F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv s))).HomotopyCategory :=
  transposedFiberMapFunctor p φ F m s (Limits.pullback.fst p s) (pullbackFst_over_point p s)

private theorem transposedFiberFunctor_obj_mk (s : Δ[0] ⟶ S)
    (x : (Limits.pullback p s) _⦋0⦌) :
    (transposedFiberFunctor p φ F m s).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (transposedFiberObj p φ F m s (Limits.pullback.fst p s)
        (pullbackFst_over_point p s) x) :=
  rfl

private theorem transposedFiberFunctor_map_homMk (s : Δ[0] ⟶ S)
    {x y : (Limits.pullback p s) _⦋0⦌} (e : (Limits.pullback p s).Edge x y) :
    (transposedFiberFunctor p φ F m s).map (homMk e) =
      transposedFiberHom p φ F m s (Limits.pullback.fst p s) (pullbackFst_over_point p s) e :=
  transposedFiberMapFunctor_map_homMk p φ F m s (Limits.pullback.fst p s)
    (pullbackFst_over_point p s) e

end GeneralClassifier

section AmbientClassifier

variable {Z S : SSet.{u + 1}} (q : Z ⟶ S) (χ : S ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u})

private theorem ambientFiberLabel_eq (x : S _⦋0⦌) :
    straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv (SSet.const x ≫ χ)) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (SSet.const (χ.app (op ⦋0⦌) x) : Δ[0] ⟶ _)) := by
  rw [SSet.const_comp]
  exact (coherentNerveVertexEquiv_apply _).symm

private theorem classifierFiber_over_point (x : S _⦋0⦌) {K : SSet.{u + 1}} (j : K ⟶ Z)
    (hj : j ≫ q = SSet.const x) :
    j ≫ (q ≫ χ) = SSet.const (SSet.yonedaEquiv (SSet.const x ≫ χ)) := by
  rw [← Category.assoc, hj, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private def ambientClassifierHom :
    Over.mk (q ≫ χ) ⟶
      (coherentUnstraighteningFunctor ambientLabel).obj ambientMarkedEvaluation.{u}.diagram :=
  m

/-- Genuine functor on the homotopy category of any fixed fiber `j : K ⟶ Z` over
`x : S _⦋0⦌` (including `pullback q (SSet.const x)` and `correspondenceFiber` via
`intoTotal`), induced by `transposedFiberEdge` using the original classifier `m`. -/
private def classifierFiberMapFunctor (x : S _⦋0⦌) {K : SSet.{u + 1}} (j : K ⟶ Z)
    (hj : j ≫ q = SSet.const x) :
    K.HomotopyCategory ⥤
      (ambientMarkedEvaluation.{u}.diagram.presheaf.value
        (straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv (SSet.const x ≫ χ)))).HomotopyCategory :=
  transposedFiberMapFunctor (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram
    (ambientClassifierHom q χ m) (SSet.const x ≫ χ) j (classifierFiber_over_point q χ x j hj)

set_option backward.isDefEq.respectTransparency false in
private theorem classifierFiberMapFunctor_obj_mk (x : S _⦋0⦌) {K : SSet.{u + 1}} (j : K ⟶ Z)
    (hj : j ≫ q = SSet.const x) (v : K _⦋0⦌) :
    (classifierFiberMapFunctor q χ m x j hj).obj (HomotopyCategory.mk v) =
      HomotopyCategory.mk (SSet.yonedaEquiv
        (transposedVertex (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m
            (SSet.yonedaEquiv.symm (j.app (op ⦋0⦌) v)) ≫
          eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value
            (pointCollapsedLabel (q ≫ χ) ambientLabel _ (SSet.const x ≫ χ)
              (fiberVertex_over_point (q ≫ χ) (SSet.const x ≫ χ) j
                (classifierFiber_over_point q χ x j hj) v))))) :=
  congrArg HomotopyCategory.mk
    (transposedFiberObj_eq (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram
      (ambientClassifierHom q χ m) (SSet.const x ≫ χ) j
      (classifierFiber_over_point q χ x j hj) v)

set_option backward.isDefEq.respectTransparency false in
private theorem classifierFiberMapFunctor_map_homMk (x : S _⦋0⦌) {K : SSet.{u + 1}} (j : K ⟶ Z)
    (hj : j ≫ q = SSet.const x) {v w : K _⦋0⦌} (e : K.Edge v w) :
    let m' := ambientClassifierHom q χ m
    let s := SSet.const x ≫ χ
    let hj' := classifierFiber_over_point q χ x j hj
    let he := fiberEdge_over_point (q ≫ χ) s j hj' e
    let ep := fiberEdge_endpoints j e
    let endpts := transposedFiberEdge_endpoints (q ≫ χ) ambientLabel
      ambientMarkedEvaluation.diagram m' (SSet.yonedaEquiv.symm (e.map j).edge) s he
    (classifierFiberMapFunctor q χ m x j hj).map (homMk e) =
      eqToHom (congrArg HomotopyCategory.mk
        ((transposedFiberVertex_congr (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m' s
          (fiberVertex_over_point (q ≫ χ) s j hj' v)
          (edgeFace_over_point (q ≫ χ) he 1) ep.1.symm).trans endpts.1.symm)) ≫
      homMk (transposedFiberEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m
        (SSet.yonedaEquiv.symm (e.map j).edge) s he) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (endpts.2.trans (transposedFiberVertex_congr (q ≫ χ) ambientLabel
          ambientMarkedEvaluation.diagram m' s
          (edgeFace_over_point (q ≫ χ) he 0)
          (fiberVertex_over_point (q ≫ χ) s j hj' w) ep.2))) := by
  intro m' s hj' he ep endpts
  exact (transposedFiberMapFunctor_map_homMk (q ≫ χ) ambientLabel
    ambientMarkedEvaluation.diagram m' s j hj' e).trans
    (transposedFiberHom_eq_transposedFiberEdge (q ≫ χ) ambientLabel
      ambientMarkedEvaluation.diagram m' s j hj' e)

private theorem mapHomotopyCategory_comp_classifierFiberMapFunctor (x : S _⦋0⦌)
    {K' K : SSet.{u + 1}} (g : K' ⟶ K) (j : K ⟶ Z) (hj : j ≫ q = SSet.const x)
    (hgj : (g ≫ j) ≫ q = SSet.const x := by rw [Category.assoc, hj, SSet.comp_const]) :
    mapHomotopyCategory g ⋙ classifierFiberMapFunctor q χ m x j hj =
      classifierFiberMapFunctor q χ m x (g ≫ j) hgj :=
  mapHomotopyCategory_comp_transposedFiberMapFunctor (q ≫ χ) ambientLabel
    ambientMarkedEvaluation.diagram (ambientClassifierHom q χ m)
    (SSet.const x ≫ χ) j (classifierFiber_over_point q χ x j hj) g
    (classifierFiber_over_point q χ x (g ≫ j) hgj)

/-- Genuine functor on the homotopy category of `pullback q (SSet.const x)` using
the original classifier `m`. -/
private def classifierFiberFunctor (x : S _⦋0⦌) :
    (Limits.pullback q (SSet.const x : Δ[0] ⟶ S)).HomotopyCategory ⥤
      (ambientMarkedEvaluation.{u}.diagram.presheaf.value
        (straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv (SSet.const x ≫ χ)))).HomotopyCategory :=
  classifierFiberMapFunctor q χ m x (Limits.pullback.fst q (SSet.const x))
    (by rw [Limits.pullback.condition, SSet.comp_const])

end AmbientClassifier

end
end HigherToposTheory.ShiftSection
