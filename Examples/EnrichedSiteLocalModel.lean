module

import HigherToposTheory.Chapter6.EnrichedSiteLocalModel
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples and discriminating controls for `EnrichedSiteLocalModel` (Toward HTT 6.5.2.15)

Exercises the exported receivers and enriched local projective model structure of
`HigherToposTheory.Chapter6.EnrichedSiteLocalModel` on concrete non-discrete enriched sites,
positive witnesses, and sharp negative controls adapted from `@Yonoha`'s contributions on
Hub `#4085` (within the verified scope: strict boundary-lifting characterizes projective fibrations
between projectively fibrant presheaves; hypercover localization and the equivalence with
hypercomplete sheaves remain open):

1. **One-object non-discrete `C₂`-enriched site control**
   ([`#4085#issuecomment-8026443555`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8026443555)):
   `enrichedOne : EnrichedCategory SSet.{0} Unit` with hom space `G = nerve (SingleObj Bit)` has
   a single vertex and a single connected component (`oneVertex`, `oneComponent`), yet has a
   nontrivial `1`-simplex (`loop_ne_id`), admits no simplicial contraction (`noContraction`), and
   its enriched collapse functor `forgetToTerminal` admits no simplicial homotopy inverse
   (`collapseNoHomotopyInverse`). Also instantiates `exists_enrichedLocalProjectiveModelCategory`
   on `enrichedOneCat` with the minimal topology.
2. **Closed-monoidal relative-boundary opposite-endpoint obstruction**
   ([`#4085#issuecomment-8026493760`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8026493760)):
   `incompatibleEndpoints_no_lift`, `incompatibleEndpointTest`, and non-surjectivity of
   `relativeBoundaryComparison endpointInclusion (terminal.from discreteBool)` on `0`-simplices via
   `hasLiftingProperty_iff_surjective_relativeBoundaryComparison_vertices`.
3. **Component-union positive witness and `n = 0` empty-source obstruction**
   ([`#4085#issuecomment-8031321881`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8031321881)):
   On the two-component simplicial set `discreteBool`, selecting `{π₀.mk true}` exercises
   `hasLiftingProperty_componentUnion_boundary_succ_parameters` for positive-degree boundaries,
   contrasted with the empty-source failure `not_hasLiftingProperty_bot_componentUnion_empty`.
4. **Two-vertex `Codisc {f, g}` enriched site control**
   ([`#4085#issuecomment-8037823267`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8037823267)):
   - Proves the strict-arrow quantifier in `robustVertexTopology` cannot be dropped:
     `singleArrowSieve_image_covers_but_not_robust` shows `Sieve.generate arrowF` has covering
     `sieveImage`, yet `Sieve.generate arrowF ∉ robustVertexTopology codiscSite codiscTopology .x`.
   - Proves the saturated preimage sieve covers via `sievePreimage_mem_robustVertexTopology_iff`.
   - Exhibits an explicit enriched presheaf arrow `emptyAtXToTerminal` (`F(x) = ⊥_ SSet`,
     `F(y) = 𝟙_ SSet`) which IS in `enrichedLocalWeakEquivalences codiscSite codiscTopology`
     (proved via `enrichedLocalWeakEquivalences_iff_sieveImage_mem`), yet is NOT in
     `SimplicialPresheafDiagram.projectiveWeakEquivalences codiscSite`.
   - Instantiates `exists_enrichedLocalProjectiveModelCategory codiscSite codiscTopology`.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedSiteLocalModel
open LeanFormalizations.Quasicategories.SimplicialComponents

namespace HigherToposTheory.Examples.EnrichedSiteLocalModel

/-! ### Auxiliary inductive types (declared before opening `Simplicial` bar notation `|X|`) -/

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

inductive TerminalObj
  | star

/-- Two objects `y`, `x` for the enriched site with `Hom(y, x) = nerve (CodiscBool)`. -/
inductive CodiscObj : Type 0
  | y
  | x
  deriving DecidableEq

/-- Indiscrete groupoid on `Bool`: a unique morphism between any two booleans. -/
structure CodiscBool : Type 0 where
  val : Bool

instance : SmallCategory CodiscBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

noncomputable section

private lemma isInitial_bot_obj {d : SimplexCategoryᵒᵖ} (z : (⊥_ SSet.{0}).obj d) : False := by
  let f : (⊥_ SSet.{0}) ⟶ (SimplicialObject.const (Type 0)).obj PEmpty := initial.to _
  exact (f.app d z).elim

abbrev codiscHom : SSet.{0} := nerve CodiscBool

def codiscHomSpace : CodiscObj → CodiscObj → SSet.{0}
  | .y, .y => 𝟙_ SSet.{0}
  | .x, .x => 𝟙_ SSet.{0}
  | .y, .x => codiscHom
  | .x, .y => ⊥_ SSet.{0}

def codiscComp : ∀ a b c : CodiscObj,
    codiscHomSpace a b ⊗ codiscHomSpace b c ⟶ codiscHomSpace a c
  | .y, .y, .y => (λ_ _).hom
  | .y, .y, .x => (λ_ _).hom
  | .y, .x, .x => (ρ_ _).hom
  | .x, .x, .x => (λ_ _).hom
  | .x, .y, _ =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.1)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro z
          exact False.elim (isInitial_bot_obj z.1) }
  | .y, .x, .y =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro z
          exact False.elim (isInitial_bot_obj z.2) }
  | .x, .x, .y => (λ_ _).hom

def emptyAtXValue : CodiscObj → SSet.{0}
  | .y => 𝟙_ SSet.{0}
  | .x => ⊥_ SSet.{0}

def emptyAtXAction : ∀ a b : CodiscObj,
    codiscHomSpace a b ⊗ emptyAtXValue b ⟶ emptyAtXValue a
  | .y, .y => (λ_ _).hom
  | .y, .x =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.2)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z
          exact False.elim (isInitial_bot_obj z.2) }
  | .x, .y =>
      { app := fun _ ↦ ↾fun z ↦ False.elim (isInitial_bot_obj z.1)
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro z
          exact False.elim (isInitial_bot_obj z.1) }
  | .x, .x => (λ_ _).hom

end

open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

/-! ### 1. One-object non-discrete `C₂`-enriched site control (`#4085#issuecomment-8026443555`) -/

section EnrichedSiteControl

noncomputable section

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
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact add_zero_left _ x
  comp_id _ _ := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact add_zero_right _ x
  assoc _ _ _ _ := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact add_assoc x.1 x.2.1 x.2.2

/-- Bundled `SmallSimplicialCategory.{0}` for the one-object `C₂`-enriched site. -/
def enrichedOneCat : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} Unit

theorem oneVertex (a b : G _⦋0⦌) : a = b := by
  apply chain_ext
  intro i hi
  change i < 0 at hi
  omega

theorem oneComponent (a b : π₀ G) : a = b := by
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  rw [oneVertex a b]

theorem loop_ne_id : edge .s ≠ edge .e := by
  intro h
  have e := congrArg (fun x : Sq 1 ↦ x.map' 0 1) h
  change Bit.s = Bit.e at e
  cases e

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
  · apply chain_ext
    intro i hi
    have h : i = 0 := by change i < 1 at hi; omega
    subst i
    rfl
  · apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl

theorem A1 : Prism.δ 1 triangleA = diagonal := by
  apply Prod.ext
  · apply chain_ext
    intro i hi
    have h : i = 0 := by change i < 1 at hi; omega
    subst i
    rfl
  · apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl

theorem A2 : Prism.δ 2 triangleA = ι₀.app (op ⦋1⦌) (edge .s) := by
  apply Prod.ext
  · apply chain_ext
    intro i hi
    have h : i = 0 := by change i < 1 at hi; omega
    subst i
    rfl
  · apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl

theorem B0 : Prism.δ 0 triangleB = ι₁.app (op ⦋1⦌) (edge .s) := by
  apply Prod.ext
  · apply chain_ext
    intro i hi
    have h : i = 0 := by change i < 1 at hi; omega
    subst i
    rfl
  · apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl

theorem B1 : Prism.δ 1 triangleB = diagonal := by
  apply Prod.ext
  · apply chain_ext
    intro i hi
    have h : i = 0 := by change i < 1 at hi; omega
    subst i
    rfl
  · apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl

theorem B2 : Prism.δ 2 triangleB = vertical := by
  apply Prod.ext
  · apply chain_ext
    intro i hi
    have h : i = 0 := by change i < 1 at hi; omega
    subst i
    rfl
  · apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl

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
    apply ConcreteCategory.hom_ext
    intro x
    apply chain_ext
    intro i hi
    rfl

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

instance trivialEnriched : EnrichedCategory SSet.{0} TerminalObj where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := isTerminalTensorUnit.hom_ext _ _
  comp_id _ _ := isTerminalTensorUnit.hom_ext _ _
  assoc _ _ _ _ := isTerminalTensorUnit.hom_ext _ _

def collapseMap : G ⟶ 𝟙_ SSet.{0} where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

def forgetToTerminal : EnrichedFunctor SSet.{0} Unit TerminalObj where
  obj _ := .star
  map _ _ := collapseMap
  map_id _ := isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := isTerminalTensorUnit.hom_ext _ _

theorem factorThroughUnit (s : 𝟙_ SSet.{0} ⟶ G) : collapseMap ≫ s = constantMap := by
  have he : s = unitMap := (SSet.unitHomEquiv G).injective (oneVertex _ _)
  subst s
  rfl

theorem collapseNoHomotopyInverse :
    ¬ ∃ s : 𝟙_ SSet.{0} ⟶ G, ∃ H : Prism ⟶ G,
      ι₀ ≫ H = 𝟙 G ∧ ι₁ ≫ H = collapseMap ≫ s := by
  rintro ⟨s, H, h0, h1⟩
  exact noContraction ⟨H, h0, h1.trans (factorThroughUnit s)⟩

/-- Instantiates the exported left-proper combinatorial enriched local projective model structure
on the non-discrete `C₂`-enriched site `enrichedOneCat` with the minimal Grothendieck topology. -/
example :
    ∃ M : HomotopicalAlgebra.ModelCategory (SimplicialPresheafDiagram enrichedOneCat), letI := M
      IsLeftProper (SimplicialPresheafDiagram enrichedOneCat) ∧
      IsCombinatorialModelCategory.{0} (SimplicialPresheafDiagram enrichedOneCat) ∧
      HomotopicalAlgebra.cofibrations (SimplicialPresheafDiagram enrichedOneCat) =
        SimplicialPresheafDiagram.projectiveCofibrations enrichedOneCat ∧
      HomotopicalAlgebra.weakEquivalences (SimplicialPresheafDiagram enrichedOneCat) =
        enrichedLocalWeakEquivalences enrichedOneCat ⊥ ∧
      HomotopicalAlgebra.fibrations (SimplicialPresheafDiagram enrichedOneCat) =
        (SimplicialPresheafDiagram.projectiveCofibrations enrichedOneCat ⊓
          enrichedLocalWeakEquivalences enrichedOneCat ⊥).rlp :=
  exists_enrichedLocalProjectiveModelCategory enrichedOneCat ⊥

end

end EnrichedSiteControl

/-! ### 2. Relative-boundary opposite-endpoint obstruction & component-union controls -/

section BoundaryAndComponentControls

noncomputable section

abbrev twoEndpoints : SSet.{0} := (Δ[0] : SSet.{0}) ⨿ Δ[0]

def endpointInclusion : twoEndpoints ⟶ (Δ[1] : SSet.{0}) :=
  coprod.desc (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))

abbrev discreteBool : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

def incompatibleEndpoints : twoEndpoints ⟶ discreteBool :=
  coprod.desc (SSet.const false) (SSet.const true)

theorem incompatibleEndpoints_no_lift :
    ¬ ∃ g : (Δ[1] : SSet.{0}) ⟶ discreteBool, endpointInclusion ≫ g = incompatibleEndpoints := by
  rintro ⟨g, hg⟩
  have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const false := by
    have t := congrArg (fun k ↦ coprod.inl ≫ k) hg
    simpa [endpointInclusion, incompatibleEndpoints, ← Category.assoc] using t
  have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const true := by
    have t := congrArg (fun k ↦ coprod.inr ≫ k) hg
    simpa [endpointInclusion, incompatibleEndpoints, ← Category.assoc] using t
  have t0 := congrArg SSet.yonedaEquiv h0
  have t1 := congrArg SSet.yonedaEquiv h1
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at t0 t1
  change SSet.yonedaEquiv g = false at t0
  change SSet.yonedaEquiv g = true at t1
  exact Bool.noConfusion (t0.symm.trans t1)

theorem incompatibleEndpointTest :
    ¬ HasLiftingProperty endpointInclusion (terminal.from discreteBool) := by
  intro h
  let _ := h
  let sq : CommSq incompatibleEndpoints endpointInclusion (terminal.from discreteBool)
      (terminal.from (Δ[1] : SSet.{0})) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact incompatibleEndpoints_no_lift ⟨sq.lift, sq.fac_left⟩

/-- Exercises the exported vertex surjectivity equivalence on the negative opposite-endpoint
fixture. -/
theorem relativeBoundaryComparison_not_surjective_vertices :
    ¬ Function.Surjective
      ((relativeBoundaryComparison endpointInclusion (terminal.from discreteBool)).app
        (op ⦋0⦌)) := by
  rw [← hasLiftingProperty_iff_surjective_relativeBoundaryComparison_vertices]
  exact incompatibleEndpointTest

/-- Positive witness for `componentUnion` on the two-component simplicial set `discreteBool`
selecting `{π₀.mk true}`: positive-degree boundary inclusions tensored with any parameter lift. -/
example (n : ℕ) (K : SSet.{0}) :
    HasLiftingProperty ((SSet.boundary (n + 1)).ι ⊗ₘ 𝟙 K)
      (componentUnion discreteBool {π₀.mk (X := discreteBool) true}).ι :=
  hasLiftingProperty_componentUnion_boundary_succ_parameters
    (X := discreteBool) {π₀.mk (X := discreteBool) true} n K

/-- Sharp `n = 0` empty-source negative control on `discreteBool`. -/
example :
    ¬ HasLiftingProperty ((⊥ : discreteBool.Subcomplex).ι)
      (componentUnion discreteBool ∅).ι :=
  letI : discreteBool.Nonempty := ⟨true⟩
  not_hasLiftingProperty_bot_componentUnion_empty discreteBool

end

end BoundaryAndComponentControls

/-! ### 3. Two-vertex `Codisc {f, g}` site: quantifier necessity & local-vs-projective control -/

section CodiscSiteControl

noncomputable section

set_option backward.isDefEq.respectTransparency false

instance codiscEnriched : EnrichedCategory SSet.{0} CodiscObj where
  Hom := codiscHomSpace
  id a := by cases a <;> exact 𝟙 _
  comp := codiscComp
  id_comp a b := by
    cases a <;> cases b
    · exact isTerminalTensorUnit.hom_ext _ _
    · simp [codiscComp]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (isInitial_bot_obj z)
    · exact isTerminalTensorUnit.hom_ext _ _
  comp_id a b := by
    cases a <;> cases b
    · exact isTerminalTensorUnit.hom_ext _ _
    · simp [codiscComp]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
      exact False.elim (isInitial_bot_obj z)
    · exact isTerminalTensorUnit.hom_ext _ _
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact isTerminalTensorUnit.hom_ext _ _
      | (simp [codiscComp]; rfl)
      | (apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨z₁, z₂, z₃⟩;
          first
          | exact False.elim (isInitial_bot_obj z₁)
          | exact False.elim (isInitial_bot_obj z₂))

/-- The two-object enriched site `codiscSite` with `Hom(y, x) = nerve (CodiscBool)`. -/
def codiscSite : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} CodiscObj

/-- The two objects of `vertexCategory codiscSite`. -/
def objY : vertexCategory codiscSite := CodiscObj.y
def objX : vertexCategory codiscSite := CodiscObj.x

/-- The two distinct degree-0 arrows `f₀, g₀ : y ⟶ x` in `vertexCategory codiscSite`. -/
def arrowF : objY ⟶ objX :=
  nerveEquiv.symm ⟨false⟩

def arrowG : objY ⟶ objX :=
  nerveEquiv.symm ⟨true⟩

theorem arrowF_ne_arrowG : arrowF ≠ arrowG := by
  intro h
  have h' := congrArg (fun a ↦ (nerveEquiv a).val) h
  simp [arrowF, arrowG] at h'

theorem homMk_arrowF_eq_arrowG :
    (vertexToComponentFunctor codiscSite).map arrowF =
      (vertexToComponentFunctor codiscSite).map arrowG :=
  π₀.sound (nerve.edgeMk (show (⟨false⟩ : CodiscBool) ⟶ ⟨true⟩ from PUnit.unit))

/-- Every morphism `y ⟶ x` in `ComponentCategory codiscSite` equals the class of `arrowF`. -/
theorem codiscHom_subsingleton
    (α β : (vertexToComponentFunctor codiscSite).obj objY ⟶
      (vertexToComponentFunctor codiscSite).obj objX) : α = β := by
  obtain ⟨a, rfl⟩ := (vertexToComponentFunctor codiscSite).map_surjective α
  obtain ⟨b, rfl⟩ := (vertexToComponentFunctor codiscSite).map_surjective β
  obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective b
  exact π₀.sound (nerve.edgeMk (show a' ⟶ b' from PUnit.unit))

/-- The Grothendieck topology `τ` on `ComponentCategory codiscSite` in which `y → x` covers `x`
and only the maximal sieve covers `y`: a sieve `R` on `a` covers iff it contains every arrow
`of y ⟶ a`. -/
def codiscTopology : GrothendieckTopology (ComponentCategory.{0} codiscSite) where
  sieves a := {R | ∀ u : (vertexToComponentFunctor codiscSite).obj objY ⟶ a, R.arrows u}
  top_mem' _ _ := trivial
  pullback_stable' _ _ _ f hR u := hR (u ≫ f)
  transitive' _ _ hR _ hS u := by
    have h1 := hS (hR u) (𝟙 _)
    simpa [Sieve.pullback_apply] using h1

/-- Sharp negative control for `robustVertexTopology`: the strict sieve generated by `arrowF`
has covering component-image `sieveImage`, yet is NOT covering in `robustVertexTopology` (its
pullback along `arrowG` is empty). -/
theorem singleArrowSieve_image_covers_but_not_robust :
    sieveImage codiscSite (Sieve.generate (Presieve.singleton arrowF)) ∈
        codiscTopology ((vertexToComponentFunctor codiscSite).obj objX) ∧
      Sieve.generate (Presieve.singleton arrowF) ∉
        robustVertexTopology codiscSite codiscTopology objX := by
  constructor
  · intro u
    rw [codiscHom_subsingleton u ((vertexToComponentFunctor codiscSite).map arrowF),
      mem_sieveImage_iff]
    exact ⟨arrowF, rfl, Sieve.le_generate _ _ _ (Presieve.singleton_self arrowF)⟩
  · intro hrob
    have hg := hrob arrowG (𝟙 _)
    rw [mem_sieveImage_iff] at hg
    rcases hg with ⟨u, -, ⟨z, w, h, hmem, heq⟩⟩
    cases hmem
    have hu : u = 𝟙 objY := rfl
    have hw : w = 𝟙 objY := rfl
    rw [hu, hw] at heq
    have hf : 𝟙 objY ≫ arrowF = arrowF := Category.id_comp arrowF
    have hg' : 𝟙 objY ≫ arrowG = arrowG := Category.id_comp arrowG
    rw [hf, hg'] at heq
    exact arrowF_ne_arrowG heq

/-- Positive saturated-sieve witness via `sievePreimage_mem_robustVertexTopology_iff`. -/
theorem saturatedArrowSieve_covers :
    sievePreimage codiscSite
        (Sieve.generate (Presieve.singleton ((vertexToComponentFunctor codiscSite).map arrowF))) ∈
      robustVertexTopology codiscSite codiscTopology objX := by
  rw [sievePreimage_mem_robustVertexTopology_iff]
  intro u
  rw [codiscHom_subsingleton u ((vertexToComponentFunctor codiscSite).map arrowF)]
  exact Sieve.le_generate _ _ _ (Presieve.singleton_self _)

/-- The enriched presheaf on `codiscSite` with `F(x) = ⊥_ SSet.{0}` and `F(y) = 𝟙_ SSet.{0}`. -/
def emptyAtX : SimplicialPresheafDiagram codiscSite :=
  ⟨SimplicialPresheaf.ofAction emptyAtXValue emptyAtXAction
    (fun a ↦ by
      cases a
      · exact isTerminalTensorUnit.hom_ext _ _
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        exact False.elim (isInitial_bot_obj z))
    (fun a b c ↦ by
      cases a <;> cases b <;> cases c
      · exact isTerminalTensorUnit.hom_ext _ _
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, z⟩
        exact False.elim (isInitial_bot_obj z)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, z, _⟩
        exact False.elim (isInitial_bot_obj z)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, z⟩
        exact False.elim (isInitial_bot_obj z)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨z, _, _⟩
        exact False.elim (isInitial_bot_obj z)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨z, _, _⟩
        exact False.elim (isInitial_bot_obj z)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, z, _⟩
        exact False.elim (isInitial_bot_obj z)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, z⟩
        exact False.elim (isInitial_bot_obj z))⟩

/-- Terminal enriched presheaf on `codiscSite` with explicit value `𝟙_ SSet.{0}`. -/
def terminalPresheaf : SimplicialPresheafDiagram codiscSite :=
  ⟨SimplicialPresheaf.ofAction (fun _ ↦ 𝟙_ SSet.{0})
    (fun _ _ ↦ isTerminalTensorUnit.from _)
    (fun _ ↦ isTerminalTensorUnit.hom_ext _ _)
    (fun _ _ _ ↦ isTerminalTensorUnit.hom_ext _ _)⟩

/-- The unique arrow `emptyAtX ⟶ terminalPresheaf` (an objectwise Kan fibration between Kan
complexes). -/
def emptyAtXToTerminal : emptyAtX ⟶ terminalPresheaf :=
  SimplicialPresheaf.Transformation.ofAction
    (fun _ ↦ isTerminalTensorUnit.from _)
    (fun _ _ ↦ isTerminalTensorUnit.hom_ext _ _)

/-- Moving control distinguishing enriched local weak equivalences from projective weak
equivalences (`#4085#issuecomment-8037823267` §3): `emptyAtXToTerminal` IS an enriched local weak
equivalence for `(codiscSite, codiscTopology)` (verified via
`enrichedLocalWeakEquivalences_iff_sieveImage_mem`), yet is NOT a projective weak equivalence. -/
theorem emptyAtXToTerminal_local_not_projective :
    enrichedLocalWeakEquivalences codiscSite codiscTopology emptyAtXToTerminal ∧
      ¬ SimplicialPresheafDiagram.projectiveWeakEquivalences codiscSite emptyAtXToTerminal := by
  have hKanUnit : (𝟙_ SSet.{0}).KanComplex := by
    have h : HomotopicalAlgebra.IsFibrant (𝟙_ SSet.{0}) :=
      (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 (𝟙_ SSet.{0}))
        isTerminalTensorUnit).2 inferInstance
    exact h
  have hKanE : ∀ a : codiscSite, (emptyAtX.presheaf.value a).KanComplex := by
    intro a
    cases a
    · exact hKanUnit
    · constructor
      intro _ _ f hf
      rw [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
      rcases hf with ⟨n, hi⟩
      rcases hi with ⟨i⟩
      refine ⟨fun {a b} _ ↦ ?_⟩
      let j : Fin (n + 2) := if i = 0 then 1 else 0
      have hij : j ≠ i := by
        dsimp [j]
        split_ifs with hi0
        · rw [hi0]
          intro h
          have h' := congrArg Fin.val h
          simp at h'
        · exact Ne.symm hi0
      let v0 : (SSet.horn.{0} (n + 1) i).toSSet _⦋0⦌ :=
        (SSet.horn.{0} (n + 1) i).toSSet.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
          (SSet.horn.face i j hij)
      exact False.elim (isInitial_bot_obj (a.app (op ⦋0⦌) v0))
  have hKanD : ∀ a : codiscSite, (terminalPresheaf.presheaf.value a).KanComplex := fun _ ↦
    hKanUnit
  have hFib : SimplicialPresheafDiagram.projectiveFibrations codiscSite emptyAtXToTerminal := by
    intro a
    have hK : HomotopicalAlgebra.IsFibrant (emptyAtX.presheaf.value a) := hKanE a
    have _ : HomotopicalAlgebra.Fibration
        (SimplicialPresheafDiagram.component emptyAtXToTerminal a) :=
      (HomotopicalAlgebra.isFibrant_iff_of_isTerminal
        (SimplicialPresheafDiagram.component emptyAtXToTerminal a) isTerminalTensorUnit).1 hK
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance
  constructor
  · rw [enrichedLocalWeakEquivalences_iff_sieveImage_mem codiscSite codiscTopology
      emptyAtXToTerminal hKanE hKanD hFib]
    intro a n u v hsq w
    obtain ⟨f, rfl⟩ := (vertexToComponentFunctor codiscSite).map_surjective
      (X := objY) (Y := a) w
    rw [mem_sieveImage_iff]
    refine ⟨f, rfl, ?_⟩
    refine ⟨isTerminalTensorUnit.from _, isTerminalTensorUnit.hom_ext _ _,
      isTerminalTensorUnit.hom_ext _ _⟩
  · intro hproj
    have hx : simplicialGeometricWeakEquivalences
        (SimplicialPresheafDiagram.component emptyAtXToTerminal CodiscObj.x) :=
      hproj CodiscObj.x
    have hiso : IsIso (π₀Functor.map
        (SimplicialPresheafDiagram.component emptyAtXToTerminal CodiscObj.x)) :=
      simplicialGeometricWeakEquivalences_invertedBy_components _ hx
    have hbij : Function.Bijective (mapπ₀
        (SimplicialPresheafDiagram.component emptyAtXToTerminal CodiscObj.x)) :=
      (isIso_iff_bijective _).1 hiso
    obtain ⟨c, -⟩ := hbij.2 (π₀.mk (X := 𝟙_ SSet.{0}) PUnit.unit)
    obtain ⟨z, -⟩ := π₀.mk_surjective c
    exact isInitial_bot_obj z

/-- Model-category existence instantiated on the non-discrete site `(codiscSite, codiscTopology)`. -/
example :
    ∃ M : HomotopicalAlgebra.ModelCategory (SimplicialPresheafDiagram codiscSite), letI := M
      IsLeftProper (SimplicialPresheafDiagram codiscSite) ∧
      IsCombinatorialModelCategory.{0} (SimplicialPresheafDiagram codiscSite) ∧
      HomotopicalAlgebra.cofibrations (SimplicialPresheafDiagram codiscSite) =
        SimplicialPresheafDiagram.projectiveCofibrations codiscSite ∧
      HomotopicalAlgebra.weakEquivalences (SimplicialPresheafDiagram codiscSite) =
        enrichedLocalWeakEquivalences codiscSite codiscTopology ∧
      HomotopicalAlgebra.fibrations (SimplicialPresheafDiagram codiscSite) =
        (SimplicialPresheafDiagram.projectiveCofibrations codiscSite ⊓
          enrichedLocalWeakEquivalences codiscSite codiscTopology).rlp :=
  exists_enrichedLocalProjectiveModelCategory codiscSite codiscTopology

end

end CodiscSiteControl

end HigherToposTheory.Examples.EnrichedSiteLocalModel
