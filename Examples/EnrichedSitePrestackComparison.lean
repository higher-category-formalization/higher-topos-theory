module

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.PrestackComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples and discriminating controls for `EnrichedSiteLocalModel.PrestackComparison` (Toward HTT 6.5.2.15)

Exercises the unrestricted enriched prestack comparison equivalence
`Θ : N(SPr(T)°) ≃ P(N(T))` and canonical enriched Yoneda comparison `y(t) ⟶ Θ(h_t)` of
`HigherToposTheory.Chapter6.EnrichedSiteLocalModel.PrestackComparison` on a concrete non-discrete
locally Kan simplicial category `T` (adapted from `@Yonoha`'s contributions on Hub `#4085`):

## Attribution

- `@Yonoha`, [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239)
  (Step 1 route and the regular-vs-trivial `G`-action discriminating contrast for `Θ` and `y(*)`),
- `@Yonoha`, [Hub `#4085#issuecomment-8026443555`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8026443555)
  (one-object `C₂`-enriched simplicial category `enrichedOneCat` with hom space `G = nerve (SingleObj Bit)`,
  single vertex `oneVertex`, and non-contractibility `noContraction`, reused from
  `Examples/EnrichedSiteLocalModel.lean`).

## Controls proved here

1. **Locally Kan non-discrete fixture**: `enrichedOneCat` has one object `()` and hom Kan complex
   `G = nerve (SingleObj Bit)` (`locallyKan_enrichedOneCat`, via `kanComplex_nerve_of_isGroupoid`).
2. **Positive witnesses**:
   - `oppositeRealizationAugmentation_enrichedOneCat_isGeometricEquivalence`:
     `φ = C[ν] ≫ counit_{O T}` is an equivalence of simplicial categories.
   - `strictPrestackComparison_enrichedOneCat_isCategoricalEquivalence` and
     `prestackComparison_enrichedOneCat_isCategoricalEquivalence`:
     unrestricted `Θ : N(SPr(T)°) ≃ P(N(T))` is a categorical equivalence.
   - `kanValue_prestackComparison_representable`: literal evaluation of `Θ(h_*)` at `*` yields `G`.
   - `isIso_yonedaToPrestackHom_enrichedOneCat` and `isEquivalenceEdge_yonedaToPrestackEdge_enrichedOneCat`:
     the canonical enriched Yoneda comparison `y(*) ⟶ Θ(h_*)` is an equivalence in `P(N(T))`.
3. **Sharp negative / moving contrast (`Θ` genuinely remembers the higher simplicial `G`-action)**:
   - Compare the representable diagram `R := representableDiagram enrichedOneCat ()` (value `G`,
     regular `G`-action `addMap`, projectively bifibrant) against `trivialActionDiagram` (value `G`,
     trivial `G`-action `snd`, projectively fibrant).
   - Both have literally the same underlying Kan complex `G` and identical `degreeZeroActionMap` on
     every `0`-simplex morphism of `enrichedOneCat` (`degreeZeroActionMap_representable_eq_trivialAction`).
   - Taking an actual projective cofibrant replacement `q : QTriv ⟶ trivialActionDiagram` (so
     `QTriv` is projectively bifibrant and `component q ()` is a weak homotopy equivalence), we prove:
     * `not_iso_prestackComparison_representable_trivialAction`:
       `Θ(R)` is NOT equivalent to `Θ(QTriv)` in `Ho(P(N(T)))`.
     * `not_iso_yoneda_prestackComparison_trivialAction`:
       `y(*)` is NOT equivalent to `Θ(QTriv)` in `Ho(P(N(T)))` (contrasting directly with the
       positive witness `isIso_yonedaToPrestackHom_enrichedOneCat` showing `y(*) ≅ Θ(R)`).
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedSiteLocalModel
  HigherToposTheory.EnrichedPresheafEmbedding HigherToposTheory.LocalModelStructure
  HigherToposTheory.PresheafModels
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)

namespace HigherToposTheory.Examples.EnrichedSitePrestackComparison

/-! ### Auxiliary inductive type (declared before opening `Simplicial` notation) -/

inductive Bit
  | e
  | s
  deriving DecidableEq

def plus : Bit → Bit → Bit
  | .e, b => b
  | .s, .e => .s
  | .s, .s => .e

instance : Group Bit where
  mul := plus
  one := .e
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl

open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. One-object locally Kan `C₂`-enriched category `enrichedOneCat` -/

abbrev C₂Cat := SingleObj Bit
abbrev G : SSet.{0} := nerve C₂Cat
abbrev Sq (n : ℕ) := ComposableArrows C₂Cat n
abbrev v : C₂Cat := SingleObj.star Bit

def pair (a b : Bit) : Sq 2 :=
  ComposableArrows.mk₂ (X₀ := v) (X₁ := v) (X₂ := v) a b

def edge (a : Bit) : Sq 1 :=
  ComposableArrows.mk₁ (X₀ := v) (X₁ := v) a

theorem eqToHom_one {x y : C₂Cat} (h : x = y) : eqToHom h = (1 : Bit) := by
  subst y
  rfl

theorem chain_ext {n : ℕ} {a b : Sq n}
    (h : ∀ (i : ℕ) (hi : i < n), a.map' i (i + 1) = b.map' i (i + 1)) : a = b := by
  apply ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _)
  intro i hi
  rw [h i hi, eqToHom_one, SingleObj.comp_as_mul, SingleObj.comp_as_mul]
  change (b.map' i (i + 1) : Bit) = (1 : Bit) * (b.map' i (i + 1) : Bit) * (1 : Bit)
  simp

def zeroChain (n : ℕ) : Sq n := (Functor.const _).obj v

def addChain {n : ℕ} (a b : Sq n) : Sq n where
  obj _ := v
  map f := plus (a.map f) (b.map f)
  map_id i := by
    rw [a.map_id, b.map_id]
    rfl
  map_comp f g := by
    rw [a.map_comp, b.map_comp]
    change plus (plus (a.map g) (a.map f)) (plus (b.map g) (b.map f)) =
      plus (plus (a.map g) (b.map g)) (plus (a.map f) (b.map f))
    exact (show ∀ x y z w : Bit, plus (plus x y) (plus z w) = plus (plus x z) (plus y w) from by
      intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> rfl) _ _ _ _

def unitMap : 𝟙_ SSet.{0} ⟶ G where
  app n := ↾fun _ ↦ zeroChain n.unop.len
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply chain_ext
    intro i hi
    rfl

def addMap : G ⊗ G ⟶ G where
  app _ := ↾fun z ↦ addChain z.1 z.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply chain_ext
    intro i hi
    rfl

theorem add_zero_left (n : ℕ) (a : Sq n) : addChain (zeroChain n) a = a := by
  apply chain_ext
  intro i hi
  rfl

theorem add_zero_right (n : ℕ) (a : Sq n) : addChain a (zeroChain n) = a := by
  apply chain_ext
  intro i hi
  change plus (a.map' i (i + 1)) .e = a.map' i (i + 1)
  exact (show ∀ x : Bit, plus x .e = x from by intro x; cases x <;> rfl) _

theorem add_assoc {n : ℕ} (a b c : Sq n) :
    addChain (addChain a b) c = addChain a (addChain b c) := by
  apply chain_ext
  intro i hi
  change plus (plus (a.map' i (i + 1)) (b.map' i (i + 1))) (c.map' i (i + 1)) =
    plus (a.map' i (i + 1)) (plus (b.map' i (i + 1)) (c.map' i (i + 1)))
  exact (show ∀ x y z : Bit, plus (plus x y) z = plus x (plus y z) from by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl) _ _ _

instance enrichedOne : EnrichedCategory SSet.{0} Unit where
  Hom _ _ := G
  id _ := unitMap
  comp _ _ _ := addMap
  id_comp _ _ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact add_zero_left _ x
  comp_id _ _ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact add_zero_right _ x
  assoc _ _ _ _ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact add_assoc x.1 x.2.1 x.2.2

/-- Bundled `SmallSimplicialCategory.{0}` for the one-object `C₂`-enriched category. -/
def enrichedOneCat : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} Unit

/-- `G = nerve (SingleObj Bit)` is a Kan complex because `SingleObj Bit` is a groupoid. -/
instance kanComplex_G : G.KanComplex := by
  let : Groupoid C₂Cat := SingleObj.groupoid Bit
  exact kanComplex_nerve_of_isGroupoid C₂Cat

/-- `enrichedOneCat` is locally Kan. -/
instance locallyKan_enrichedOneCat (x y : enrichedOneCat) : (x ⟶[SSet.{0}] y).KanComplex :=
  kanComplex_G

theorem oneVertex (a b : G _⦋0⦌) : a = b := by
  apply chain_ext
  intro i hi
  change i < 0 at hi
  omega

abbrev Prism := G ⊗ (Δ[1] : SSet.{0})

def cutMap (j : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i.val ≤ j.val then 0 else 1, by
    intro a b hab
    by_cases h : b.val ≤ j.val
    · have ha : a.val ≤ j.val := le_trans hab h
      simp [h, ha]
    · simp [h]; by_cases ha : a.val ≤ j.val <;> simp [ha]⟩

def vertical : Prism _⦋1⦌ := (edge .e, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
def diagonal : Prism _⦋1⦌ := (edge .s, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
def triangleA : Prism _⦋2⦌ := (pair .s .e, stdSimplex.objEquiv.symm (cutMap 1))
def triangleB : Prism _⦋2⦌ := (pair .e .s, stdSimplex.objEquiv.symm (cutMap 0))

theorem A0 : Prism.δ 0 triangleA = vertical := by
  apply Prod.ext
  · apply chain_ext; intro i hi; have h : i = 0 := by change i < 1 at hi; omega
    subst i; rfl
  · apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl

theorem A1 : Prism.δ 1 triangleA = diagonal := by
  apply Prod.ext
  · apply chain_ext; intro i hi; have h : i = 0 := by change i < 1 at hi; omega
    subst i; rfl
  · apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl

theorem A2 : Prism.δ 2 triangleA = ι₀.app (op ⦋1⦌) (edge .s) := by
  apply Prod.ext
  · apply chain_ext; intro i hi; have h : i = 0 := by change i < 1 at hi; omega
    subst i; rfl
  · apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl

theorem B0 : Prism.δ 0 triangleB = ι₁.app (op ⦋1⦌) (edge .s) := by
  apply Prod.ext
  · apply chain_ext; intro i hi; have h : i = 0 := by change i < 1 at hi; omega
    subst i; rfl
  · apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl

theorem B1 : Prism.δ 1 triangleB = diagonal := by
  apply Prod.ext
  · apply chain_ext; intro i hi; have h : i = 0 := by change i < 1 at hi; omega
    subst i; rfl
  · apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl

theorem B2 : Prism.δ 2 triangleB = vertical := by
  apply Prod.ext
  · apply chain_ext; intro i hi; have h : i = 0 := by change i < 1 at hi; omega
    subst i; rfl
  · apply SSet.stdSimplex.ext; intro j; fin_cases j <;> rfl

def edgeValue (H : Prism ⟶ G) (z : Prism _⦋1⦌) : Bit :=
  (H.app (op ⦋1⦌) z : Sq 1).map' 0 1

theorem edgeValue_face (H : Prism ⟶ G) (z : Prism _⦋2⦌) (j : Fin 3) :
    edgeValue H (Prism.δ j z) = (G.δ j (H.app (op ⦋2⦌) z) : Sq 1).map' 0 1 := by
  have e := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ j).op) z
  change H.app (op ⦋1⦌) (Prism.δ j z) = G.δ j (H.app (op ⦋2⦌) z) at e
  unfold edgeValue
  rw [e]

theorem triangleValue (H : Prism ⟶ G) (z : Prism _⦋2⦌) :
    edgeValue H (Prism.δ 1 z) = plus (edgeValue H (Prism.δ 0 z)) (edgeValue H (Prism.δ 2 z)) := by
  rw [edgeValue_face, edgeValue_face, edgeValue_face]
  let q : Sq 2 := H.app (op ⦋2⦌) z
  change (q.map' 0 2 : Bit) = plus (q.map' 1 2) (q.map' 0 1)
  rw [q.map'_comp 0 1 2]
  rfl

def constantMap : G ⟶ G where
  app n := ↾fun _ ↦ zeroChain n.unop.len
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro x; apply chain_ext; intro i hi; rfl

theorem noContraction : ¬ ∃ H : Prism ⟶ G, ι₀ ≫ H = 𝟙 G ∧ ι₁ ≫ H = constantMap := by
  rintro ⟨H, h0, h1⟩
  have a := triangleValue H triangleA
  rw [A0, A1, A2] at a
  have b := triangleValue H triangleB
  rw [B0, B1, B2] at b
  have p := congrArg (fun f : G ⟶ G ↦ (f.app (op ⦋1⦌) (edge .s) : Sq 1).map' 0 1) h0
  change edgeValue H (ι₀.app (op ⦋1⦌) (edge .s)) = Bit.s at p
  have q := congrArg (fun f : G ⟶ G ↦ (f.app (op ⦋1⦌) (edge .s) : Sq 1).map' 0 1) h1
  change edgeValue H (ι₁.app (op ⦋1⦌) (edge .s)) = Bit.e at q
  rw [p] at a
  rw [q] at b
  have impossible := a.symm.trans b
  exact (show ∀ x : Bit, plus x .s ≠ plus .e x from by intro x; cases x <;> decide) _ impossible

/-! ### 2. Positive witnesses on `enrichedOneCat` -/

/-- `φ = C[ν] ≫ counit_{O T}` is a geometric equivalence for `T = enrichedOneCat`. -/
theorem oppositeRealizationAugmentation_enrichedOneCat_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence (oppositeRealizationAugmentation enrichedOneCat) :=
  oppositeRealizationAugmentation_isGeometricEquivalence enrichedOneCat

/-- `strictPrestackComparison` is a categorical equivalence on `enrichedOneCat`. -/
theorem strictPrestackComparison_enrichedOneCat_isCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence
      (strictPrestackComparison enrichedOneCat (strictPresheafModel enrichedOneCat)) :=
  strictPrestackComparison_isCategoricalEquivalence enrichedOneCat
    (strictPresheafModel enrichedOneCat)

/-- `prestackComparison enrichedOneCat : N(SPr(T)°) ⟶ P(N(T))` is a categorical equivalence. -/
theorem prestackComparison_enrichedOneCat_isCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence (prestackComparison enrichedOneCat) :=
  prestackComparison_isCategoricalEquivalence enrichedOneCat

/-- Literal evaluation of `Θ(h_*)` at `()` yields `G`. -/
theorem kanValue_prestackComparison_representable :
    (presheaves.kanValue (prestackRepresentableImage enrichedOneCat ())
      (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())).obj = G :=
  kanValue_prestackComparison_vertex enrichedOneCat
    (presheafRepresentable_isCofibrant enrichedOneCat ())
    (presheafRepresentable_isFibrant enrichedOneCat ()) ()

/-- The canonical enriched Yoneda comparison `y(*) ⟶ Θ(h_*)` is an isomorphism in `Ho(P(N(T)))`. -/
theorem isIso_yonedaToPrestackHom_enrichedOneCat :
    IsIso (yonedaToPrestackHom enrichedOneCat ()) :=
  isIso_yonedaToPrestackHom enrichedOneCat ()

/-- The representing edge `yonedaToPrestackEdge enrichedOneCat ()` is an equivalence edge. -/
theorem isEquivalenceEdge_yonedaToPrestackEdge_enrichedOneCat :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (yonedaToPrestackEdge enrichedOneCat ()).edge) :=
  isEquivalenceEdge_yonedaToPrestackEdge enrichedOneCat ()

/-! ### 3. Negative / moving contrast: regular `G`-action vs trivial `G`-action -/

/-- The enriched presheaf on `enrichedOneCat` with value `G` and trivial `G`-action `snd`. -/
def trivialActionDiagram : SimplicialPresheafDiagram enrichedOneCat :=
  ⟨SimplicialPresheaf.ofAction
    (fun _ ↦ G)
    (fun _ _ ↦ CartesianMonoidalCategory.snd G G)
    (fun _ ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl)
    (fun _ _ _ ↦ by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, _⟩; rfl)⟩

/-- `trivialActionDiagram` is projectively fibrant because `G` is a Kan complex. -/
theorem trivialActionDiagram_isFibrant :
    letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
    IsFibrant trivialActionDiagram := by
  let := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
  exact (SimplicialPresheafDiagram.isFibrant_iff_kanComplex enrichedOneCat
    (PresheafModels.projectiveModelCategory_fibrations enrichedOneCat)
    trivialActionDiagram).2 (fun _ ↦ kanComplex_G)

/-- The representable diagram `h_*` (regular `G`-action) and `trivialActionDiagram` (trivial
`G`-action) have identical underlying Kan complex `G` and identical `degreeZeroActionMap` on
every `0`-simplex morphism of `enrichedOneCat`. -/
theorem degreeZeroActionMap_representable_eq_trivialAction
    (g : ((() : enrichedOneCat) ⟶[SSet.{0}] ()) _⦋0⦌) :
    degreeZeroActionMap enrichedOneCat (representableDiagram enrichedOneCat ()) g =
      degreeZeroActionMap enrichedOneCat trivialActionDiagram g := by
  have hg : g = zeroChain 0 := oneVertex g (zeroChain 0)
  subst hg
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro w
  change addChain (G.map (SimplexCategory.isTerminalZero.op.to d) (zeroChain 0)) w = w
  have h0 : G.map (SimplexCategory.isTerminalZero.op.to d) (zeroChain 0) = zeroChain d.unop.len := by
    apply chain_ext; intro i hi; rfl
  rw [h0]
  exact add_zero_left _ w

/-- A genuine projective cofibrant replacement `q : QTriv ⟶ trivialActionDiagram` in
`SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat`. -/
theorem exists_trivialAction_cofibrantReplacement :
    letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
    ∃ (QTriv : SimplicialPresheafDiagram enrichedOneCat) (q : QTriv ⟶ trivialActionDiagram),
      IsCofibrant QTriv ∧ IsFibrant QTriv ∧
      simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component q ()) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
  let fac := MorphismProperty.factorizationData
    (cofibrations (SimplicialPresheafDiagram enrichedOneCat))
    (trivialFibrations (SimplicialPresheafDiagram enrichedOneCat))
    (initial.to trivialActionDiagram)
  have hcQ : IsCofibrant fac.Z := by
    rw [isCofibrant_iff, cofibration_iff, initialIsInitial.hom_ext (initial.to fac.Z) fac.i]
    exact fac.hi
  have hfT : IsFibrant trivialActionDiagram := trivialActionDiagram_isFibrant
  have hfQ : IsFibrant fac.Z := by
    rw [isFibrant_iff, fibration_iff]
    rw [terminalIsTerminal.hom_ext (terminal.from fac.Z)
      (fac.p ≫ terminal.from trivialActionDiagram)]
    exact (fibrations _).comp_mem _ _ fac.hp.1 ((fibration_iff _).1 ((isFibrant_iff _).1 hfT))
  have hwe_comp : simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component fac.p ()) := by
    have hW : weakEquivalences (SimplicialPresheafDiagram enrichedOneCat) fac.p := fac.hp.2
    rw [PresheafModels.projectiveModelCategory_weakEquivalences] at hW
    exact hW ()
  exact ⟨fac.Z, fac.p, hcQ, hfQ, hwe_comp⟩

/-- Every morphism `g : representableDiagram enrichedOneCat () ⟶ trivialActionDiagram` has
`component g () = constantMap`. -/
theorem component_hom_representable_to_trivialAction
    (g : representableDiagram enrichedOneCat () ⟶ trivialActionDiagram) :
    SimplicialPresheafDiagram.component g () = constantMap := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
  have hnat := ConcreteCategory.congr_hom (CC := fun T : Type 0 ↦ T)
    (NatTrans.congr_app (SimplicialPresheaf.Transformation.action_naturality g () ()) d)
    (k, (eId SSet.{0} (() : enrichedOneCat)).app d PUnit.unit)
  rw [representablePresheaf_action] at hnat
  change (SimplicialPresheafDiagram.component g ()).app d (addChain k (zeroChain d.unop.len)) =
    (SimplicialPresheafDiagram.component g ()).app d (zeroChain d.unop.len) at hnat
  rw [add_zero_right] at hnat
  rw [hnat]
  have h0 : (SimplicialPresheafDiagram.component g ()).app (op ⦋0⦌) (zeroChain 0) = zeroChain 0 :=
    oneVertex _ _
  have hnat0 := ConcreteCategory.congr_hom
    ((SimplicialPresheafDiagram.component g ()).naturality (SimplexCategory.isTerminalZero.op.to d))
    (zeroChain 0)
  have hz : G.map (SimplexCategory.isTerminalZero.op.to d) (zeroChain 0) = zeroChain d.unop.len := by
    apply chain_ext; intro i hi; rfl
  change (SimplicialPresheafDiagram.component g ()).app d
      (G.map (SimplexCategory.isTerminalZero.op.to d) (zeroChain 0)) =
    G.map (SimplexCategory.isTerminalZero.op.to d)
      ((SimplicialPresheafDiagram.component g ()).app (op ⦋0⦌) (zeroChain 0)) at hnat0
  rw [hz, h0, hz] at hnat0
  exact hnat0

/-- `constantMap : G ⟶ G` is NOT a weak homotopy equivalence (via `LocalizedKanMaps` and
`noContraction`). -/
theorem not_weakEquivalence_constantMap :
    ¬ simplicialGeometricWeakEquivalences constantMap := by
  intro hwe
  let L := simplicialGeometricWeakEquivalences.{0}.Q
  have hIso : IsIso (L.map constantMap) :=
    Localization.inverts L simplicialGeometricWeakEquivalences constantMap hwe
  have hidem : constantMap ≫ constantMap = constantMap := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hL : L.map (𝟙 G) = L.map constantMap := by
    rw [L.map_id]
    apply (cancel_mono (L.map constantMap)).1
    rw [Category.id_comp, ← L.map_comp, hidem]
  obtain ⟨H⟩ := (map_into_kan_eq_iff_homotopy_of_geometric_localization L (𝟙 G) constantMap).1 hL
  exact noContraction ⟨H.h, H.h₀, H.h₁⟩

/-- **Sharp negative / moving contrast for `Θ`**: for ANY projectively bifibrant cofibrant
replacement `q : QTriv ⟶ trivialActionDiagram` (with `component q ()` a weak homotopy equivalence),
`Θ(representableDiagram enrichedOneCat ())` is NOT isomorphic to `Θ(QTriv)` in `Ho(P(N(T)))` —
even though `representableDiagram enrichedOneCat ()` and `trivialActionDiagram` share the exact
same underlying Kan complex `G` and the exact same `degreeZeroActionMap`. -/
theorem not_iso_prestackComparison_representable_trivialAction
    (QTriv : SimplicialPresheafDiagram enrichedOneCat)
    (q : QTriv ⟶ trivialActionDiagram)
    (hcQ : letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat; IsCofibrant QTriv)
    (hfQ : letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat; IsFibrant QTriv)
    (hq : simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component q ())) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
    ¬ Nonempty
      (HomotopyCategory.mk (prestackRepresentableImage enrichedOneCat ()) ≅
        HomotopyCategory.mk ((prestackComparison enrichedOneCat).app (op ⦋0⦌)
          (presheafBifibrantVertex enrichedOneCat hcQ hfQ))) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
  rintro ⟨eΘ⟩
  have hEq : (mapHomotopyCategory (prestackComparison enrichedOneCat)).IsEquivalence :=
    (prestackComparison_isCategoricalEquivalence enrichedOneCat).isEquivalence_mapHomotopyCategory
  let := hEq
  let ePre : HomotopyCategory.mk (presheafRepresentableVertex enrichedOneCat ()) ≅
      HomotopyCategory.mk (presheafBifibrantVertex enrichedOneCat hcQ hfQ) :=
    (mapHomotopyCategory (prestackComparison enrichedOneCat)).preimageIso
      (eqToIso (mapHomotopyCategory_obj_mk (prestackComparison enrichedOneCat) _) ≪≫
        eΘ ≪≫
        eqToIso (mapHomotopyCategory_obj_mk (prestackComparison enrichedOneCat) _).symm)
  let := simplicialPresheafEnrichedOrdinaryCategory (B := enrichedOneCat)
  let B := ForgetEnrichment SSet.{1}
    (bifibrantSimplicialCategory.{0, 1, 0, 1} (SimplicialPresheafDiagram enrichedOneCat))
  let X₀ : B := ForgetEnrichment.of SSet.{1}
    (ULift.up ⟨representableDiagram enrichedOneCat (),
      presheafRepresentable_isCofibrant enrichedOneCat (),
      presheafRepresentable_isFibrant enrichedOneCat ()⟩)
  let Y₀ : B := ForgetEnrichment.of SSet.{1} (ULift.up ⟨QTriv, hcQ, hfQ⟩)
  obtain ⟨u, hu⟩ := homMk_simplicialNerveEdge_surjective (C := B) X₀ Y₀ ePre.hom
  let u₀ : 𝟙_ SSet.{0} ⟶
      (representableDiagram enrichedOneCat () ⟶[SSet.{0}] QTriv) :=
    { app := fun d ↦ ↾fun _ ↦ ((ForgetEnrichment.homTo SSet.{1} u).app d PUnit.unit).down
      naturality := fun d e φ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨⟩
        have hnat := ConcreteCategory.congr_hom ((ForgetEnrichment.homTo SSet.{1} u).naturality φ)
          PUnit.unit
        exact congrArg ULift.down hnat }
  let f : representableDiagram enrichedOneCat () ⟶ QTriv :=
    (eHomEquiv SSet.{0} (C := SimplicialPresheafDiagram enrichedOneCat)).symm u₀
  have hf_eq : u = ForgetEnrichment.homOf SSet.{1} (X := X₀) (Y := Y₀)
      (Functor.LaxMonoidal.ε SSet.uliftFunctor.{1, 0} ≫
        SSet.uliftFunctor.{1, 0}.map
          (eHomEquiv SSet.{0} (C := SimplicialPresheafDiagram enrichedOneCat) f)) := by
    refine (ForgetEnrichment.homOf_homTo SSet.{1} u).symm.trans ?_
    congr 1
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply ULift.ext
    have hf₀ : (eHomEquiv SSet.{0} (C := SimplicialPresheafDiagram enrichedOneCat) f) = u₀ :=
      Equiv.apply_symm_apply _ _
    exact (congrArg (fun ψ : 𝟙_ SSet.{0} ⟶ _ ↦ ψ.app d PUnit.unit) hf₀).symm
  have hIsoΘf : IsIso (homMk ((presheafBifibrantEdge enrichedOneCat
      (presheafRepresentable_isCofibrant enrichedOneCat ())
      (presheafRepresentable_isFibrant enrichedOneCat ()) hcQ hfQ f).map
      (prestackComparison enrichedOneCat))) := by
    have hmap := (mapHomotopyCategory (prestackComparison enrichedOneCat)).map_isIso ePre.hom
    rw [← hu, hf_eq] at hmap
    rwa [mapHomotopyCategory_map_homMk] at hmap
  let ev := evalAtVertex
    (printedYonedaEvaluationVertex (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())) spaces.{0}
  let p := (presheafBifibrantEdge enrichedOneCat
      (presheafRepresentable_isCofibrant enrichedOneCat ())
      (presheafRepresentable_isFibrant enrichedOneCat ()) hcQ hfQ f).map
      (prestackComparison enrichedOneCat)
  have hIsoEv : IsIso (homMk (p.map ev)) := by
    let := hIsoΘf
    have hmap := (mapHomotopyCategory ev).map_isIso (homMk p)
    rwa [mapHomotopyCategory_map_homMk] at hmap
  have hwe_ve : simplicialGeometricWeakEquivalences
      (presheaves.kanValueMap p (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())).hom := by
    rw [← isIso_homMk_spacesEdgeOfHom_iff]
    exact isIso_homMk_of_edge_eq (p.map ev) _
      (presheaves.spacesEdgeOfHom_kanValueMap p
        (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())).symm
      hIsoEv
  have hcomp_ve := kanValueMap_prestackComparison_hom enrichedOneCat
    (presheafRepresentable_isCofibrant enrichedOneCat ())
    (presheafRepresentable_isFibrant enrichedOneCat ()) hcQ hfQ f ()
  have hwe_f : simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component f ()) := by
    rw [hcomp_ve] at hwe_ve
    have h1 := simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso
        (eqToHom (kanValue_prestackComparison_vertex enrichedOneCat
          (presheafRepresentable_isCofibrant enrichedOneCat ())
          (presheafRepresentable_isFibrant enrichedOneCat ()) ()).symm))
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hwe_ve
        (simplicialGeometricWeakEquivalences.of_isIso
          (eqToHom (kanValue_prestackComparison_vertex enrichedOneCat hcQ hfQ ()))))
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp] using h1
  have hwe_fq : simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component (f ≫ q) ()) := by
    rw [SimplicialPresheafDiagram.component_comp]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hwe_f hq
  rw [component_hom_representable_to_trivialAction (f ≫ q)] at hwe_fq
  exact not_weakEquivalence_constantMap hwe_fq

/-- **Sharp Yoneda contrast**: `y(*)` is NOT isomorphic to `Θ(QTriv)` in `Ho(P(N(T)))` (contrasting
with `isIso_yonedaToPrestackHom_enrichedOneCat`, which proves `y(*) ≅ Θ(h_*)`). -/
theorem not_iso_yoneda_prestackComparison_trivialAction
    (QTriv : SimplicialPresheafDiagram enrichedOneCat)
    (q : QTriv ⟶ trivialActionDiagram)
    (hcQ : letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat; IsCofibrant QTriv)
    (hfQ : letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat; IsFibrant QTriv)
    (hq : simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component q ())) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
    ¬ Nonempty
      (HomotopyCategory.mk (X := presheaves (simplicialNerveFunctor.obj enrichedOneCat))
          (printedYonedaVertex (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())) ≅
        HomotopyCategory.mk ((prestackComparison enrichedOneCat).app (op ⦋0⦌)
          (presheafBifibrantVertex enrichedOneCat hcQ hfQ))) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
  rintro ⟨eY⟩
  exact not_iso_prestackComparison_representable_trivialAction QTriv q hcQ hfQ hq
    ⟨(asIso (yonedaToPrestackHom enrichedOneCat ())).symm ≪≫ eY⟩

/-- Packaged witness combining `exists_trivialAction_cofibrantReplacement` with the negative
contrasts for both `Θ(h_*)` and `y(*)`. -/
theorem exists_trivialAction_replacement_not_iso_representable_or_yoneda :
    letI := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
    ∃ (QTriv : SimplicialPresheafDiagram enrichedOneCat)
      (hcQ : IsCofibrant QTriv) (hfQ : IsFibrant QTriv),
      ¬ Nonempty (HomotopyCategory.mk (prestackRepresentableImage enrichedOneCat ()) ≅
        HomotopyCategory.mk ((prestackComparison enrichedOneCat).app (op ⦋0⦌)
          (presheafBifibrantVertex enrichedOneCat hcQ hfQ))) ∧
      ¬ Nonempty (HomotopyCategory.mk (X := presheaves (simplicialNerveFunctor.obj enrichedOneCat))
          (printedYonedaVertex (EnrichedSiteLocalModel.nerveVertex enrichedOneCat ())) ≅
        HomotopyCategory.mk ((prestackComparison enrichedOneCat).app (op ⦋0⦌)
          (presheafBifibrantVertex enrichedOneCat hcQ hfQ))) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory enrichedOneCat
  obtain ⟨QTriv, q, hcQ, hfQ, hq⟩ := exists_trivialAction_cofibrantReplacement
  exact ⟨QTriv, hcQ, hfQ,
    not_iso_prestackComparison_representable_trivialAction QTriv q hcQ hfQ hq,
    not_iso_yoneda_prestackComparison_trivialAction QTriv q hcQ hfQ hq⟩

end

end HigherToposTheory.Examples.EnrichedSitePrestackComparison
