module

public import HigherToposTheory.Chapter2.NCategories
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Independence of the two conditions in HTT Definition 2.3.4.1 for Proposition 2.3.4.5

Companion independence witnesses for HTT Definition 2.3.4.1 and Proposition 2.3.4.5
(IAS HTT, April 9, 2017, printed pp. 106–108,
[PDF pp. 124–126](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=124)).

## Background and attribution

In the printed proof of HTT Proposition 2.3.4.5 (`(3) ⇒ (1)`), Lurie cites "condition (2)" of
Definition 2.3.4.1 for injectivity of the nerve-adjunction unit on edges and "condition (3)" for
injectivity in dimensions `> 1`, whereas Definition 2.3.4.1 has only two numbered conditions:

1. homotopic `n`-simplices relative to `∂Δⁿ` are equal (`IsNCategory.eq_of_isHomotopicRelOver`);
2. for `m > n`, `m`-simplices with the same boundary are equal (`IsNCategory.eq_of_boundary_eq`).

This proof-citation erratum was reported by `Dharmavati213` on
[Hub #1831](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1831)
and confirmed against the April 9, 2017 IAS PDF by `encosllo` in
[Hub #1831#issuecomment-7892029411](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1831#issuecomment-7892029411).

This module formalizes the two complementary Kan-complex independence witnesses designed by
`Yonoha` on Hub #1831:

* **Triangle-labeling Kan complex (`triangleLabeling`)**, adapted from `Yonoha`'s construction in
  [Hub #1831#issuecomment-7945052925](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1831#issuecomment-7945052925):
  `n`-simplices are Boolean labelings of literal order maps `⦋2⦌ ⟶ ⦋n⦌` forced `false` on
  non-monomorphisms. Every monomorphism extends into `triangleLabeling` (hence it is a Kan complex
  and quasicategory); its vertices and edges are unique (so Condition (1) holds for `n = 1`, the
  unique edge is `σ₀`, and the nerve-adjunction unit is bijective in degrees `0` and `1`); boundary
  restrictions are bijective in every degree `m > 2`; yet it has two distinct `2`-simplices
  (`degenerateTriangle` and `nondegenerateTriangle`) sharing the same boundary `∂Δ²` (so Condition
  (2) fails at `m = 2`) which are identified by every simplicial map into the nerve of any category
  (so no map into a nerve is a monomorphism, `nerveAdjunction.unit.app triangleLabeling` is neither
  a monomorphism nor an isomorphism, and `¬ IsNCategory 1 triangleLabeling`).
* **Edge-labeling Kan complex (`edgeLabeling`)**, adapted from `Yonoha`'s complementary
  construction in
  [Hub #1831#issuecomment-7947716291](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1831#issuecomment-7947716291):
  `n`-simplices are `Fin 3`-labelings of literal order maps `⦋1⦌ ⟶ ⦋n⦌` forced `0` on
  non-monomorphisms (constant maps). Every monomorphism extends into `edgeLabeling` (hence it is a
  Kan complex and quasicategory); its vertices are unique; boundary restrictions are bijective in
  every degree `m > 1` (so Condition (2) holds for `n = 1`); yet it has two distinct nondegenerate
  loops (`loopOne` and `loopTwo`, labels `1` and `2`) sharing the same boundary `∂Δ¹` and joined by
  an explicit relative-homotopy cylinder `loopHomotopyCylinder : Δ¹ ⊗ Δ¹ ⟶ edgeLabeling` with
  constant boundary and degenerate vertex strands `σ₀` (witnessing `IsHomotopicRelOver` over
  `⊤_ SSet`, refuting Condition (1) for `n = 1`, refuting `IsNCategory 1 edgeLabeling`, and
  showing every map into any ordinary nerve — including `nerveAdjunction.unit.app edgeLabeling` —
  identifies `loopOne` and `loopTwo`).

No external third-party repository code is vendored or adapted.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u v

namespace HigherToposTheory.NCategoryConditionIndependence

noncomputable section

/-! ### General nondegenerate `d`-simplex labelings -/

/-- A labeling of all simplex maps `⦋d⦌ ⟶ n` by values in `α` that is forced to take the default
value `z` on every non-monomorphism. -/
@[ext]
structure SimplexLabel (d : ℕ) (α : Type u) (z : α) (n : SimplexCategory) : Type u where
  /-- The label assigned to each simplex map `⦋d⦌ ⟶ n`. -/
  label : (⦋d⦌ ⟶ n) → α
  /-- Non-monomorphisms receive the basepoint label `z`. -/
  label_eq_of_not_mono : ∀ f : ⦋d⦌ ⟶ n, ¬ Mono f → label f = z

/-- The constant (all-`z`) labeling in degree `n`. -/
def SimplexLabel.const (d : ℕ) {α : Type u} (z : α) (n : SimplexCategory) :
    SimplexLabel d α z n where
  label := fun _ ↦ z
  label_eq_of_not_mono := fun _ _ ↦ rfl

@[simp]
theorem SimplexLabel.const_label (d : ℕ) {α : Type u} (z : α) (n : SimplexCategory)
    (f : ⦋d⦌ ⟶ n) : (SimplexLabel.const d z n).label f = z := rfl

/-- The simplicial set whose `n`-simplices are `α`-labelings of literal order maps `⦋d⦌ ⟶ ⦋n⦌`
forced to equal `z` on non-monomorphisms, with simplicial structure given by postcomposition. -/
def nondegenerateLabels (d : ℕ) (α : Type u) (z : α) : SSet.{u} where
  obj n := SimplexLabel d α z n.unop
  map g := TypeCat.ofHom fun ℓ ↦
    { label := fun f ↦ ℓ.label (f ≫ g.unop)
      label_eq_of_not_mono := fun f hf ↦
        ℓ.label_eq_of_not_mono (f ≫ g.unop) (fun hfg ↦ hf (mono_of_mono f g.unop)) }
  map_id _ := by
    ext ℓ f
    simp
  map_comp _ _ := by
    ext ℓ f
    simp

/-- Evaluate a simplex of `nondegenerateLabels d α z` at an order map `f : ⦋d⦌ ⟶ n.unop`. -/
abbrev labelAt {d : ℕ} {α : Type u} {z : α} {n : SimplexCategoryᵒᵖ}
    (ℓ : (nondegenerateLabels d α z).obj n) (f : ⦋d⦌ ⟶ n.unop) : α :=
  SimplexLabel.label ℓ f

@[ext]
theorem nondegenerateLabels_obj_ext {d : ℕ} {α : Type u} {z : α} {n : SimplexCategoryᵒᵖ}
    {ℓ₁ ℓ₂ : (nondegenerateLabels d α z).obj n}
    (h : ∀ f : ⦋d⦌ ⟶ n.unop, labelAt ℓ₁ f = labelAt ℓ₂ f) : ℓ₁ = ℓ₂ :=
  SimplexLabel.ext (funext h)

@[simp]
theorem nondegenerateLabels_map_label {d : ℕ} {α : Type u} {z : α}
    {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) (ℓ : (nondegenerateLabels d α z).obj m)
    (f : ⦋d⦌ ⟶ n.unop) :
    labelAt ((nondegenerateLabels d α z).map g ℓ) f = labelAt ℓ (f ≫ g.unop) := rfl

/-- Every endomorphism of `⦋d⦌` that is a monomorphism in `SimplexCategory` is the identity. -/
private theorem simplex_eq_id_of_mono {d : ℕ} (f : ⦋d⦌ ⟶ ⦋d⦌) [Mono f] : f = 𝟙 ⦋d⦌ := by
  have : IsIso f := (SimplexCategory.isIso_iff_of_mono f).2 rfl
  have hf : Function.Bijective (fun i : Fin (d + 1) ↦ f i) :=
    ⟨SimplexCategory.mono_iff_injective.mp inferInstance,
      Finite.injective_iff_surjective.mp (SimplexCategory.mono_iff_injective.mp inferInstance)⟩
  have hmono : StrictMono (fun i : Fin (d + 1) ↦ f i) :=
    f.toOrderHom.monotone.strictMono_of_injective hf.1
  have hval : ∀ i : Fin (d + 1), f i = i := by
    intro i
    have hle : i ≤ f i := hmono.id_le i
    have hge : f i ≤ i := by
      by_contra hlt
      have hinv : StrictMono (fun j : Fin (d + 1) ↦ (inv f) j) :=
        (inv f).toOrderHom.monotone.strictMono_of_injective
          (SimplexCategory.mono_iff_injective.mp inferInstance)
      have h1 : f i ≤ (inv f) (f i) := hinv.id_le (f i)
      have h2 : (inv f) (f i) = i := by
        change (f ≫ inv f) i = i
        simp
      rw [h2] at h1
      exact hlt h1
    exact le_antisymm hge hle
  ext i
  exact congrArg Fin.val (hval i)

/-- If `f : ⦋d⦌ ⟶ n` is not a monomorphism, then `K.map f.op x` is a degenerate `d`-simplex. -/
theorem map_mem_degenerate_of_not_mono {K : SSet.{u}} {d : ℕ} {n : SimplexCategory}
    (f : ⦋d⦌ ⟶ n) (hf : ¬ Mono f) (x : K.obj (op n)) :
    K.map f.op x ∈ K.degenerate d := by
  have hle : (image f).len ≤ d := SimplexCategory.len_le_of_epi (factorThruImage f)
  have hlt : (image f).len < d := by
    refine lt_of_le_of_ne hle fun heq ↦ hf ?_
    have : IsIso (factorThruImage f) :=
      (SimplexCategory.isIso_iff_of_epi (factorThruImage f)).2 heq.symm
    rw [← image.fac f]
    infer_instance
  refine ⟨(image f).len, hlt, factorThruImage f ≫ eqToHom (SimplexCategory.mk_len _).symm,
    K.map (eqToHom (SimplexCategory.mk_len _) ≫ image.ι f).op x, ?_⟩
  rw [← comp_apply, ← K.map_comp, ← op_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, image.fac]

/-- Build a morphism `K ⟶ nondegenerateLabels d α z` from any `d`-simplex labeling function
`c : K _⦋d⦌ → α` that takes the value `z` on all degenerate `d`-simplices. -/
def homOfLabelFn {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    (c : K _⦋d⦌ → α) (hc : ∀ x ∈ K.degenerate d, c x = z) :
    K ⟶ nondegenerateLabels d α z where
  app n := TypeCat.ofHom fun x ↦
    { label := fun f ↦ c (K.map f.op x)
      label_eq_of_not_mono := fun f hf ↦ hc _ (map_mem_degenerate_of_not_mono f hf x) }
  naturality _ _ g := by
    ext x f
    change c (K.map f.op (K.map g x)) = c (K.map (f ≫ g.unop).op x)
    rw [op_comp, Quiver.Hom.op_unop, K.map_comp, comp_apply]

@[simp]
theorem homOfLabelFn_app_label {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    (c : K _⦋d⦌ → α) (hc : ∀ x ∈ K.degenerate d, c x = z)
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) (f : ⦋d⦌ ⟶ n.unop) :
    labelAt ((homOfLabelFn c hc).app n x) f = c (K.map f.op x) := rfl

/-- Extract the underlying `d`-simplex labeling function of a morphism
`φ : K ⟶ nondegenerateLabels d α z`. -/
def labelFnOfHom {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    (φ : K ⟶ nondegenerateLabels d α z) (x : K _⦋d⦌) : α :=
  labelAt (φ.app (op ⦋d⦌) x) (𝟙 ⦋d⦌)

/-- The extracted `d`-simplex labeling function takes the value `z` on degenerate `d`-simplices. -/
theorem labelFnOfHom_eq_of_degenerate {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    (φ : K ⟶ nondegenerateLabels d α z) {x : K _⦋d⦌} (hx : x ∈ K.degenerate d) :
    labelFnOfHom φ x = z := by
  obtain ⟨m, hm, g, y, rfl⟩ := hx
  unfold labelFnOfHom
  rw [NatTrans.naturality_apply]
  change labelAt (φ.app (op ⦋m⦌) y) (𝟙 ⦋d⦌ ≫ g) = z
  rw [Category.id_comp]
  refine (φ.app (op ⦋m⦌) y).label_eq_of_not_mono g fun hmono ↦ ?_
  have := SimplexCategory.len_le_of_mono g
  exact Nat.not_le_of_lt hm this

@[simp]
theorem labelFnOfHom_homOfLabelFn {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    (c : K _⦋d⦌ → α) (hc : ∀ x ∈ K.degenerate d, c x = z) (x : K _⦋d⦌) :
    labelFnOfHom (homOfLabelFn c hc) x = c x := by
  simp [labelFnOfHom]

@[simp]
theorem homOfLabelFn_labelFnOfHom {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    (φ : K ⟶ nondegenerateLabels d α z) :
    homOfLabelFn (labelFnOfHom φ) (fun _ hx ↦ labelFnOfHom_eq_of_degenerate φ hx) = φ := by
  ext n x f
  change labelAt (φ.app (op ⦋d⦌) (K.map f.op x)) (𝟙 ⦋d⦌) = labelAt (φ.app n x) f
  rw [NatTrans.naturality_apply]
  simp

/-- Morphisms `K ⟶ nondegenerateLabels d α z` are in canonical bijection with functions
`K _⦋d⦌ → α` taking the value `z` on degenerate `d`-simplices. -/
def homEquivLabelFn {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α} :
    (K ⟶ nondegenerateLabels d α z) ≃ { c : K _⦋d⦌ → α // ∀ x ∈ K.degenerate d, c x = z } where
  toFun φ := ⟨labelFnOfHom φ, fun _ hx ↦ labelFnOfHom_eq_of_degenerate φ hx⟩
  invFun c := homOfLabelFn c.1 c.2
  left_inv φ := homOfLabelFn_labelFnOfHom φ
  right_inv c := by
    ext x
    exact labelFnOfHom_homOfLabelFn c.1 c.2 x

/-- Extensionality for morphisms into `nondegenerateLabels d α z`: two morphisms are equal iff
their extracted `d`-simplex label functions agree. -/
theorem hom_ext_labelFn {K : SSet.{u}} {d : ℕ} {α : Type u} {z : α}
    {φ ψ : K ⟶ nondegenerateLabels d α z}
    (h : ∀ x : K _⦋d⦌, labelFnOfHom φ x = labelFnOfHom ψ x) : φ = ψ := by
  apply homEquivLabelFn.injective
  ext x
  exact h x

/-- Every morphism from `A` into `nondegenerateLabels d α z` extends across any monomorphism
`i : A ⟶ B` by setting labels outside the image of `i` to `z`. -/
theorem exists_extension_of_mono {d : ℕ} {α : Type u} {z : α}
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (φ : A ⟶ nondegenerateLabels d α z) :
    ∃ ψ : B ⟶ nondegenerateLabels d α z, i ≫ ψ = φ := by
  classical
  let c : B _⦋d⦌ → α := fun b ↦
    if h : ∃ a : A _⦋d⦌, i.app (op ⦋d⦌) a = b then labelFnOfHom φ h.choose else z
  have hc : ∀ b ∈ B.degenerate d, c b = z := by
    intro b hb
    dsimp only [c]
    split_ifs with h
    · refine labelFnOfHom_eq_of_degenerate φ ?_
      rw [← SSet.degenerate_iff_of_mono i h.choose, h.choose_spec]
      exact hb
    · rfl
  refine ⟨homOfLabelFn c hc, hom_ext_labelFn fun a ↦ ?_⟩
  simp only [labelFnOfHom, NatTrans.comp_app, comp_apply, homOfLabelFn_app_label,
    op_id, B.map_id, id_apply]
  dsimp only [c]
  split_ifs with h
  · have hinj : Function.Injective (i.app (op ⦋d⦌)) :=
      (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app i).mp inferInstance (op ⦋d⦌))
    rw [hinj h.choose_spec]
    rfl
  · exact absurd ⟨a, rfl⟩ h

/-- The terminal map `nondegenerateLabels d α z ⟶ ⊤_ SSet` has the right lifting property with
respect to every monomorphism in `SSet`. -/
theorem hasLiftingProperty_terminal_from_of_mono {d : ℕ} {α : Type u} {z : α}
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (terminal.from (nondegenerateLabels d α z)) where
  sq_hasLift {f _} _ := by
    obtain ⟨ψ, hψ⟩ := exists_extension_of_mono i f
    exact ⟨⟨{ l := ψ, fac_left := hψ, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Every `nondegenerateLabels d α z` is a Kan complex (in fact contractible, lifting against all
monomorphisms, hence all horn inclusions). -/
instance kanComplex_nondegenerateLabels (d : ℕ) (α : Type u) (z : α) :
    (nondegenerateLabels d α z).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨ψ, hψ⟩ := exists_extension_of_mono (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
    hf.desc
  refine ⟨ψ, fun j hj ↦ ?_⟩
  rw [← horn.ι_ι (i := i) j hj, Category.assoc, hψ, horn.IsCompatible.ι_desc]

/-- Every `nondegenerateLabels d α z` is an ∞-category (quasicategory). -/
instance quasicategory_nondegenerateLabels (d : ℕ) (α : Type u) (z : α) :
    (nondegenerateLabels d α z).Quasicategory := inferInstance

/-- Below degree `d`, every simplex of `nondegenerateLabels d α z` is the constant `z`-labeling. -/
@[instance_reducible]
def unique_nondegenerateLabels_of_lt {d k : ℕ} (hk : k < d) (α : Type u) (z : α) :
    Unique ((nondegenerateLabels d α z) _⦋k⦌) where
  default := SimplexLabel.const d z ⦋k⦌
  uniq ℓ := by
    refine nondegenerateLabels_obj_ext fun f ↦ ?_
    refine SimplexLabel.label_eq_of_not_mono ℓ f fun hmono ↦ ?_
    have := SimplexCategory.len_le_of_mono f
    exact Nat.not_le_of_lt hk this

/-- Strictly above degree `d`, restriction along `(∂Δ[m]).ι : ∂Δ[m] ⟶ Δ[m]` into
`nondegenerateLabels d α z` is bijective. -/
theorem bijective_boundary_ι_comp_nondegenerateLabels {d m : ℕ} (hm : d < m)
    (α : Type u) (z : α) :
    Function.Bijective (fun σ : Δ[m] ⟶ nondegenerateLabels d α z ↦
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ) := by
  refine ⟨fun σ σ' hσσ' ↦ hom_ext_labelFn fun x ↦ ?_,
    fun φ ↦ exists_extension_of_mono (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι φ⟩
  have hx : x ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
    rw [boundary_obj_eq_univ d m hm]
    trivial
  dsimp only at hσσ'
  change labelAt (((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ).app (op ⦋d⦌) ⟨x, hx⟩) (𝟙 ⦋d⦌) =
    labelAt (((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ').app (op ⦋d⦌) ⟨x, hx⟩) (𝟙 ⦋d⦌)
  rw [hσσ']

/-- Construct the `d`-simplex of `nondegenerateLabels d α z` assigning `a` to `𝟙 ⦋d⦌` and `z` to
all non-monomorphisms. -/
def simplexOfValue (d : ℕ) {α : Type u} (z a : α) : (nondegenerateLabels d α z) _⦋d⦌ :=
  SimplexLabel.mk
    (fun f ↦ by
      classical
      exact if Mono f then a else z)
    (fun f hf ↦ by
      classical
      simp [hf])

@[simp]
theorem simplexOfValue_label_id (d : ℕ) {α : Type u} (z a : α) :
    labelAt (simplexOfValue d z a) (𝟙 ⦋d⦌) = a := by
  classical
  have hmono : Mono (𝟙 ⦋d⦌) := inferInstance
  simp [labelAt, simplexOfValue, hmono]

@[simp]
theorem simplexOfValue_self_eq_const (d : ℕ) {α : Type u} (z : α) :
    simplexOfValue d z z = (SimplexLabel.const d z ⦋d⦌ : (nondegenerateLabels d α z) _⦋d⦌) := by
  classical
  refine nondegenerateLabels_obj_ext fun f ↦ ?_
  simp [labelAt, simplexOfValue]

/-- A `d`-simplex of `nondegenerateLabels d α z` with `d ≥ 1` is nondegenerate iff its label on
`𝟙 ⦋d⦌` differs from `z`. -/
theorem mem_nonDegenerate_nondegenerateLabels_iff {d : ℕ} (hd : 0 < d) {α : Type u} {z : α}
    (x : (nondegenerateLabels d α z) _⦋d⦌) :
    x ∈ (nondegenerateLabels d α z).nonDegenerate d ↔ labelAt x (𝟙 ⦋d⦌) ≠ z := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  constructor
  · intro hnd hz
    apply hnd
    refine ⟨0, hd, SimplexCategory.const ⦋d⦌ ⦋0⦌ 0,
      (SimplexLabel.const d z ⦋0⦌ : (nondegenerateLabels d α z) _⦋0⦌), ?_⟩
    refine nondegenerateLabels_obj_ext fun f ↦ ?_
    by_cases hf : Mono f
    · have : Mono f := hf
      rw [simplex_eq_id_of_mono f, hz]
      rfl
    · exact (SimplexLabel.label_eq_of_not_mono x f hf).symm
  · intro hne hdeg
    obtain ⟨m, hm, g, y, rfl⟩ := hdeg
    apply hne
    change labelAt y (𝟙 ⦋d⦌ ≫ g) = z
    rw [Category.id_comp]
    refine SimplexLabel.label_eq_of_not_mono y g fun hmono ↦ ?_
    exact Nat.not_le_of_lt hm (SimplexCategory.len_le_of_mono g)

/-- Two `d`-simplices of `nondegenerateLabels d α z` automatically agree on `∂Δ[d]`, because all
simplices of degree `< d` are unique. -/
theorem boundary_comp_eq_of_nondegenerateLabels {d : ℕ} {α : Type u} {z : α}
    (σ σ' : Δ[d] ⟶ nondegenerateLabels d α z) :
    (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ σ =
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ σ' := by
  cases d with
  | zero =>
    ext
  | succ k =>
    refine boundary.hom_ext fun i ↦ ?_
    rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    have : Unique ((nondegenerateLabels (k + 1) α z) _⦋k⦌) :=
      unique_nondegenerateLabels_of_lt (Nat.lt_succ_self k) α z
    exact Subsingleton.elim _ _

/-! ### Witness 1: Triangle-labeling Kan complex (Condition (1) holds, Condition (2) fails) -/

/-- `Yonoha`'s first Kan-complex independence witness for HTT Definition 2.3.4.1 / Proposition
2.3.4.5 (Hub `#1831#issuecomment-7945052925`): `n`-simplices are Boolean labelings of literal order
maps `⦋2⦌ ⟶ ⦋n⦌` forced `false` on non-monomorphisms. -/
abbrev triangleLabeling : SSet.{u} :=
  nondegenerateLabels 2 (ULift.{u} Bool) (ULift.up false)

/-- Every monomorphism lifts against `triangleLabeling ⟶ ⊤_ SSet`. -/
theorem hasLiftingProperty_terminal_from_triangleLabeling_of_mono
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (terminal.from triangleLabeling.{u}) :=
  hasLiftingProperty_terminal_from_of_mono i

instance kanComplex_triangleLabeling : triangleLabeling.{u}.KanComplex :=
  kanComplex_nondegenerateLabels 2 (ULift.{u} Bool) (ULift.up false)

instance quasicategory_triangleLabeling : triangleLabeling.{u}.Quasicategory := inferInstance

/-- `triangleLabeling` has a unique vertex. -/
instance unique_triangleLabeling_zero : Unique (triangleLabeling.{u} _⦋0⦌) :=
  unique_nondegenerateLabels_of_lt (by decide) (ULift.{u} Bool) (ULift.up false)

/-- `triangleLabeling` has a unique edge. -/
instance unique_triangleLabeling_one : Unique (triangleLabeling.{u} _⦋1⦌) :=
  unique_nondegenerateLabels_of_lt (by decide) (ULift.{u} Bool) (ULift.up false)

/-- The sole edge of `triangleLabeling` is the degenerate edge `σ₀` on the unique vertex. -/
theorem triangleLabeling_edge_eq_σ (e : triangleLabeling.{u} _⦋1⦌) :
    e = triangleLabeling.{u}.σ 0 default :=
  Subsingleton.elim _ _

/-- All edges `Δ¹ ⟶ triangleLabeling` are equal. -/
theorem triangleLabeling_edge_hom_eq (σ σ' : Δ[1] ⟶ triangleLabeling.{u}) : σ = σ' :=
  SSet.yonedaEquiv.injective (Subsingleton.elim _ _)

/-- Printed Condition (1) of HTT Definition 2.3.4.1 holds for `triangleLabeling` with `n = 1`. -/
theorem triangleLabeling_condition1 :
    ∀ (k : ℕ), (k : ℤ) = 1 → ∀ σ σ' : Δ[k] ⟶ triangleLabeling.{u},
      IsHomotopicRelOver (terminal.from triangleLabeling.{u}) (boundary k).ι
        ((boundary k).ι ≫ σ) (σ ≫ terminal.from triangleLabeling.{u}) σ σ' → σ = σ' := by
  intro k hk σ σ' _
  obtain rfl : k = 1 := by omega
  exact triangleLabeling_edge_hom_eq σ σ'

/-- The homotopy category of `triangleLabeling` has subsingleton hom-sets. -/
private theorem subsingleton_hom_homotopyCategory_triangleLabeling
    (a b : triangleLabeling.{u}.HomotopyCategory) : Subsingleton (a ⟶ b) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  congr 1
  exact Edge.ext (Subsingleton.elim _ _)

private theorem subsingleton_nerve_homotopyCategory_triangleLabeling (k : ℕ) :
    Subsingleton ((nerve triangleLabeling.{u}.HomotopyCategory) _⦋k⦌) := by
  have : Unique triangleLabeling.{u}.HomotopyCategory := SSet.HomotopyCategory.objEquiv.unique
  have : Quiver.IsThin triangleLabeling.{u}.HomotopyCategory :=
    subsingleton_hom_homotopyCategory_triangleLabeling
  refine ⟨fun x y ↦ ComposableArrows.ext (fun i ↦ Subsingleton.elim _ _) fun i hi ↦ ?_⟩
  exact Subsingleton.elim _ _

/-- The nerve-adjunction unit `triangleLabeling ⟶ N(h triangleLabeling)` is bijective on vertices. -/
theorem bijective_nerveAdjunction_unit_triangleLabeling_zero :
    Function.Bijective ((nerveAdjunction.unit.app triangleLabeling.{u}).app (op ⦋0⦌)) := by
  have h0 : Subsingleton (triangleLabeling.{u} _⦋0⦌) := inferInstance
  have h1 : Subsingleton ((nerve triangleLabeling.{u}.HomotopyCategory) _⦋0⦌) :=
    subsingleton_nerve_homotopyCategory_triangleLabeling 0
  exact ⟨fun a b _ ↦ h0.elim a b, fun y ↦ ⟨unique_triangleLabeling_zero.default, h1.elim _ y⟩⟩

/-- The nerve-adjunction unit `triangleLabeling ⟶ N(h triangleLabeling)` is bijective on edges. -/
theorem bijective_nerveAdjunction_unit_triangleLabeling_one :
    Function.Bijective ((nerveAdjunction.unit.app triangleLabeling.{u}).app (op ⦋1⦌)) := by
  have h0 : Subsingleton (triangleLabeling.{u} _⦋1⦌) := inferInstance
  have h1 : Subsingleton ((nerve triangleLabeling.{u}.HomotopyCategory) _⦋1⦌) :=
    subsingleton_nerve_homotopyCategory_triangleLabeling 1
  exact ⟨fun a b _ ↦ h0.elim a b, fun y ↦ ⟨unique_triangleLabeling_one.default, h1.elim _ y⟩⟩

/-- Above degree `2`, boundary restriction into `triangleLabeling` is bijective. -/
theorem bijective_boundary_ι_comp_triangleLabeling {m : ℕ} (hm : 2 < m) :
    Function.Bijective (fun σ : Δ[m] ⟶ triangleLabeling.{u} ↦
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ) :=
  bijective_boundary_ι_comp_nondegenerateLabels hm (ULift.{u} Bool) (ULift.up false)

/-- The degenerate (all-`false`) `2`-simplex of `triangleLabeling`. -/
def degenerateTriangle : Δ[2] ⟶ triangleLabeling.{u} :=
  SSet.yonedaEquiv.symm (simplexOfValue 2 (ULift.up false) (ULift.up false))

/-- The nondegenerate `2`-simplex of `triangleLabeling` carrying label `true` on `𝟙 ⦋2⦌`. -/
def nondegenerateTriangle : Δ[2] ⟶ triangleLabeling.{u} :=
  SSet.yonedaEquiv.symm (simplexOfValue 2 (ULift.up false) (ULift.up true))

@[simp]
theorem degenerateTriangle_label_id :
    labelAt (SSet.yonedaEquiv degenerateTriangle.{u}) (𝟙 ⦋2⦌) = ULift.up false := by
  rw [degenerateTriangle, Equiv.apply_symm_apply]
  exact simplexOfValue_label_id 2 (ULift.up false) (ULift.up false)

@[simp]
theorem nondegenerateTriangle_label_id :
    labelAt (SSet.yonedaEquiv nondegenerateTriangle.{u}) (𝟙 ⦋2⦌) = ULift.up true := by
  simp [nondegenerateTriangle]

/-- `degenerateTriangle` is indeed a degenerate `2`-simplex. -/
theorem degenerateTriangle_mem_degenerate :
    SSet.yonedaEquiv degenerateTriangle.{u} ∈ triangleLabeling.{u}.degenerate 2 := by
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
    mem_nonDegenerate_nondegenerateLabels_iff (by decide)]
  simp

/-- `nondegenerateTriangle` is indeed a nondegenerate `2`-simplex. -/
theorem nondegenerateTriangle_mem_nonDegenerate :
    SSet.yonedaEquiv nondegenerateTriangle.{u} ∈ triangleLabeling.{u}.nonDegenerate 2 := by
  rw [mem_nonDegenerate_nondegenerateLabels_iff (by decide)]
  simp

/-- The two triangles of `triangleLabeling` are distinct. -/
theorem degenerateTriangle_ne_nondegenerateTriangle :
    degenerateTriangle.{u} ≠ nondegenerateTriangle.{u} := by
  intro h
  have := congrArg (fun σ : Δ[2] ⟶ triangleLabeling.{u} ↦ labelAt (SSet.yonedaEquiv σ) (𝟙 ⦋2⦌)) h
  simp at this

/-- The two triangles of `triangleLabeling` have equal restriction to `∂Δ²`. -/
theorem boundary_comp_degenerateTriangle_eq :
    (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ degenerateTriangle.{u} =
      (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ nondegenerateTriangle.{u} :=
  boundary_comp_eq_of_nondegenerateLabels _ _

/-- Printed Condition (2) of HTT Definition 2.3.4.1 fails for `triangleLabeling` with `n = 1`. -/
theorem not_condition2_triangleLabeling :
    ¬ (∀ (m : ℕ), (1 : ℤ) < m → ∀ σ σ' : Δ[m] ⟶ triangleLabeling.{u},
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ =
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ' → σ = σ') := fun h ↦
  degenerateTriangle_ne_nondegenerateTriangle
    (h 2 (by norm_num) degenerateTriangle nondegenerateTriangle
      boundary_comp_degenerateTriangle_eq)

/-- Every simplicial map from `triangleLabeling` into the nerve of any category identifies
`degenerateTriangle` and `nondegenerateTriangle`. -/
theorem triangleLabeling_map_nerve_eq {E : Type u} [Category.{v} E]
    (f : triangleLabeling.{max u v} ⟶ nerve E) :
    degenerateTriangle.{max u v} ≫ f = nondegenerateTriangle.{max u v} ≫ f :=
  (isNCategory_one_nerve E).eq_of_boundary_eq 2 (by norm_num) _ _ (by
    rw [← Category.assoc, boundary_comp_degenerateTriangle_eq, Category.assoc])

/-- No simplicial map from `triangleLabeling` into the nerve of any category is a monomorphism. -/
theorem not_mono_to_nerve_triangleLabeling {E : Type u} [Category.{v} E]
    (f : triangleLabeling.{max u v} ⟶ nerve E) : ¬ Mono f := fun _ ↦
  degenerateTriangle_ne_nondegenerateTriangle
    ((cancel_mono f).mp (triangleLabeling_map_nerve_eq f))

/-- The nerve-adjunction unit of `triangleLabeling` is not a monomorphism. -/
theorem not_mono_nerveAdjunction_unit_triangleLabeling :
    ¬ Mono (nerveAdjunction.unit.app triangleLabeling.{u}) :=
  not_mono_to_nerve_triangleLabeling (nerveAdjunction.unit.app triangleLabeling.{u})

/-- The nerve-adjunction unit of `triangleLabeling` is not an isomorphism. -/
theorem not_isIso_nerveAdjunction_unit_triangleLabeling :
    ¬ IsIso (nerveAdjunction.unit.app triangleLabeling.{u}) := fun _ ↦
  not_mono_nerveAdjunction_unit_triangleLabeling inferInstance

/-- `triangleLabeling` is not a `1`-category. -/
theorem not_isNCategory_one_triangleLabeling : ¬ IsNCategory 1 triangleLabeling.{u} := fun h ↦
  not_condition2_triangleLabeling h.eq_of_boundary_eq

/-! ### Witness 2: Edge-labeling Kan complex (Condition (2) holds, Condition (1) fails) -/

/-- `Yonoha`'s complementary Kan-complex independence witness for HTT Definition 2.3.4.1 /
Proposition 2.3.4.5 (Hub `#1831#issuecomment-7947716291`): `n`-simplices are `Fin 3`-labelings of
literal order maps `⦋1⦌ ⟶ ⦋n⦌` forced `0` on non-monomorphisms (constant maps). -/
abbrev edgeLabeling : SSet.{u} :=
  nondegenerateLabels 1 (ULift.{u} (Fin 3)) (ULift.up 0)

/-- Every monomorphism lifts against `edgeLabeling ⟶ ⊤_ SSet`. -/
theorem hasLiftingProperty_terminal_from_edgeLabeling_of_mono
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i (terminal.from edgeLabeling.{u}) :=
  hasLiftingProperty_terminal_from_of_mono i

instance kanComplex_edgeLabeling : edgeLabeling.{u}.KanComplex :=
  kanComplex_nondegenerateLabels 1 (ULift.{u} (Fin 3)) (ULift.up 0)

instance quasicategory_edgeLabeling : edgeLabeling.{u}.Quasicategory := inferInstance

/-- `edgeLabeling` has a unique vertex. -/
instance unique_edgeLabeling_zero : Unique (edgeLabeling.{u} _⦋0⦌) :=
  unique_nondegenerateLabels_of_lt (by decide) (ULift.{u} (Fin 3)) (ULift.up 0)

/-- For every `m > 1`, restriction along `(∂Δ[m]).ι : ∂Δ[m] ⟶ Δ[m]` into `edgeLabeling` is
bijective. -/
theorem bijective_boundary_ι_comp_edgeLabeling {m : ℕ} (hm : 1 < m) :
    Function.Bijective (fun σ : Δ[m] ⟶ edgeLabeling.{u} ↦
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ) :=
  bijective_boundary_ι_comp_nondegenerateLabels hm (ULift.{u} (Fin 3)) (ULift.up 0)

/-- Printed Condition (2) of HTT Definition 2.3.4.1 holds for `edgeLabeling` with `n = 1`. -/
theorem edgeLabeling_condition2 :
    ∀ (m : ℕ), (1 : ℤ) < m → ∀ σ σ' : Δ[m] ⟶ edgeLabeling.{u},
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ =
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ' → σ = σ' := by
  intro m hm σ σ' h
  exact (bijective_boundary_ι_comp_edgeLabeling (by omega)).1 h

/-- The loop `Δ¹ ⟶ edgeLabeling` assigning label `c : Fin 3` to `𝟙 ⦋1⦌` and `0` to constant maps. -/
def loopOfFin (c : Fin 3) : Δ[1] ⟶ edgeLabeling.{u} :=
  SSet.yonedaEquiv.symm (simplexOfValue 1 (ULift.up 0) (ULift.up c))

@[simp]
theorem loopOfFin_label_id (c : Fin 3) :
    labelAt (SSet.yonedaEquiv (loopOfFin.{u} c)) (𝟙 ⦋1⦌) = ULift.up c := by
  simp [loopOfFin]

/-- First nondegenerate loop in `edgeLabeling` (label `1`). -/
def loopOne : Δ[1] ⟶ edgeLabeling.{u} := loopOfFin 1

/-- Second nondegenerate loop in `edgeLabeling` (label `2`). -/
def loopTwo : Δ[1] ⟶ edgeLabeling.{u} := loopOfFin 2

@[simp]
theorem loopOne_label_id :
    labelAt (SSet.yonedaEquiv loopOne.{u}) (𝟙 ⦋1⦌) = ULift.up 1 :=
  loopOfFin_label_id 1

@[simp]
theorem loopTwo_label_id :
    labelAt (SSet.yonedaEquiv loopTwo.{u}) (𝟙 ⦋1⦌) = ULift.up 2 :=
  loopOfFin_label_id 2

/-- `loopOne` is a nondegenerate `1`-simplex of `edgeLabeling`. -/
theorem loopOne_mem_nonDegenerate :
    SSet.yonedaEquiv loopOne.{u} ∈ edgeLabeling.{u}.nonDegenerate 1 := by
  rw [mem_nonDegenerate_nondegenerateLabels_iff (by decide)]
  simp

/-- `loopTwo` is a nondegenerate `1`-simplex of `edgeLabeling`. -/
theorem loopTwo_mem_nonDegenerate :
    SSet.yonedaEquiv loopTwo.{u} ∈ edgeLabeling.{u}.nonDegenerate 1 := by
  rw [mem_nonDegenerate_nondegenerateLabels_iff (by decide)]
  simp

/-- `loopOne` and `loopTwo` are distinct. -/
theorem loopOne_ne_loopTwo : loopOne.{u} ≠ loopTwo.{u} := by
  intro h
  have := congrArg (fun σ : Δ[1] ⟶ edgeLabeling.{u} ↦ labelAt (SSet.yonedaEquiv σ) (𝟙 ⦋1⦌)) h
  simp at this

/-- `loopOne` and `loopTwo` have equal restriction to `∂Δ¹`. -/
theorem boundary_comp_loopOne_eq :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopOne.{u} =
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopTwo.{u} :=
  boundary_comp_eq_of_nondegenerateLabels _ _

/-- The `1`-simplex labeling function on `Δ¹ ⊗ Δ¹` defining the relative-homotopy cylinder from
`loopOne` to `loopTwo`: `0` when the first projection is constant, and `1` or `2` according to the
starting time vertex `p.2 0` otherwise. -/
def loopCylinderLabelFn (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌) : ULift.{u} (Fin 3) :=
  if p.1 0 = p.1 1 then ULift.up 0
  else if p.2 0 = 0 then ULift.up 1
  else ULift.up 2

theorem loopCylinderLabelFn_eq_zero_of_degenerate
    {p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌}
    (hp : p ∈ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).degenerate 1) :
    loopCylinderLabelFn p = ULift.up 0 := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hp
  obtain ⟨i, v, rfl⟩ := hp
  have hfst : (((Δ[1] : SSet.{u}) ⊗ Δ[1]).σ i v).1 0 =
      (((Δ[1] : SSet.{u}) ⊗ Δ[1]).σ i v).1 1 := by
    fin_cases i
    rfl
  exact ite_eq_left_iff.mpr fun h ↦ absurd hfst h

/-- Explicit cylinder `Δ¹ ⊗ Δ¹ ⟶ edgeLabeling` exhibiting `loopOne` and `loopTwo` as homotopic
relative to `∂Δ¹` over `⊤_ SSet`. -/
def loopHomotopyCylinder : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ edgeLabeling.{u} :=
  homOfLabelFn loopCylinderLabelFn (fun _ hp ↦ loopCylinderLabelFn_eq_zero_of_degenerate hp)

@[simp]
theorem loopHomotopyCylinder_app_label {n : SimplexCategoryᵒᵖ}
    (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj n) (f : ⦋1⦌ ⟶ n.unop) :
    labelAt (loopHomotopyCylinder.{u}.app n x) f =
      loopCylinderLabelFn (((Δ[1] : SSet.{u}) ⊗ Δ[1]).map f.op x) := rfl

/-- Helper: characterize `loopOfFin c` on a `1`-simplex `x : Δ[1] _⦋1⦌`. -/
private theorem labelFnOfHom_loopOfFin (c : Fin 3) (x : (Δ[1] : SSet.{u}) _⦋1⦌) :
    labelFnOfHom (loopOfFin.{u} c) x =
      if x 0 = x 1 then ULift.up 0 else ULift.up c := by
  change labelAt ((SSet.yonedaEquiv.symm
    (simplexOfValue 1 (ULift.up 0) (ULift.up c))).app (op ⦋1⦌) x) (𝟙 ⦋1⦌) = _
  rw [SSet.yonedaEquiv_symm_app]
  change labelAt (simplexOfValue 1 (ULift.up 0) (ULift.up c))
    (𝟙 ⦋1⦌ ≫ stdSimplex.objEquiv x) = _
  rw [Category.id_comp]
  by_cases hmono : Mono (stdSimplex.objEquiv x)
  · have hne : x 0 ≠ x 1 := fun h01 ↦ by
      have hinj := SimplexCategory.mono_iff_injective.mp hmono
      exact Fin.zero_ne_one (hinj h01)
    classical
    simp [labelAt, simplexOfValue, hmono, hne]
  · have heq : x 0 = x 1 := by
      by_contra hne
      apply hmono
      rw [SimplexCategory.mono_iff_injective]
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl
    classical
    simp [labelAt, simplexOfValue, hmono, heq]

/-- At time `0`, `loopHomotopyCylinder` restricts to `loopOne`. -/
theorem ι₀_comp_loopHomotopyCylinder :
    ι₀ ≫ loopHomotopyCylinder.{u} = loopOne.{u} := by
  refine hom_ext_labelFn fun x ↦ ?_
  change loopCylinderLabelFn (ι₀.app (op ⦋1⦌) x) = labelFnOfHom (loopOfFin.{u} 1) x
  rw [labelFnOfHom_loopOfFin]
  simp [loopCylinderLabelFn]

/-- At time `1`, `loopHomotopyCylinder` restricts to `loopTwo`. -/
theorem ι₁_comp_loopHomotopyCylinder :
    ι₁ ≫ loopHomotopyCylinder.{u} = loopTwo.{u} := by
  refine hom_ext_labelFn fun x ↦ ?_
  change loopCylinderLabelFn (ι₁.app (op ⦋1⦌) x) = labelFnOfHom (loopOfFin.{u} 2) x
  rw [labelFnOfHom_loopOfFin]
  simp [loopCylinderLabelFn]

/-- Every `1`-simplex of `∂Δ¹` has equal endpoints (`x 0 = x 1`), i.e. is constant. -/
private theorem boundary_one_edge_const
    (x : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)) :
    x.1 0 = x.1 1 := by
  obtain ⟨x, hx⟩ := x
  rw [mem_boundary_iff_notMem_range] at hx
  obtain ⟨i, hi⟩ := hx
  have h0 : (x 0).val ≠ i.val := fun h ↦ hi ⟨0, Fin.ext h⟩
  have h1 : (x 1).val ≠ i.val := fun h ↦ hi ⟨1, Fin.ext h⟩
  dsimp only
  exact Fin.ext (by omega)

/-- Along `∂Δ¹ ⊗ Δ¹`, `loopHomotopyCylinder` is constant with value `(∂Δ¹).ι ≫ loopOne`. -/
theorem boundary_whiskerRight_comp_loopHomotopyCylinder :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ loopHomotopyCylinder.{u} =
      fst _ _ ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopOne.{u} := by
  refine hom_ext_labelFn fun p ↦ ?_
  have hconst : p.1.1 0 = p.1.1 1 := boundary_one_edge_const p.1
  have hL : labelFnOfHom ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫
      loopHomotopyCylinder.{u}) p = ULift.up 0 := by
    change loopCylinderLabelFn
      (((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[1]).app (op ⦋1⦌) p) = ULift.up 0
    exact ite_eq_left_iff.mpr fun h ↦ absurd hconst h
  have hR : labelFnOfHom (fst _ _ ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
      loopOne.{u}) p = ULift.up 0 := by
    change labelFnOfHom (loopOfFin.{u} 1) p.1.1 = ULift.up 0
    rw [labelFnOfHom_loopOfFin]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hconst h
  exact hL.trans hR.symm

/-- Every vertex strand of `loopHomotopyCylinder` is the degenerate edge `σ₀` on the unique vertex. -/
theorem cylinderEdge_loopHomotopyCylinder (b : (Δ[1] : SSet.{u}) _⦋0⦌) :
    cylinderEdge loopHomotopyCylinder.{u} b =
      edgeLabeling.{u}.σ 0 unique_edgeLabeling_zero.default := by
  refine nondegenerateLabels_obj_ext fun f ↦ ?_
  by_cases hf : Mono f
  · have : Mono f := hf
    rw [simplex_eq_id_of_mono f]
    change loopCylinderLabelFn
      ((lift (SSet.const b) (𝟙 Δ[1])).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))) = ULift.up 0
    have hfst : ((lift (SSet.const b) (𝟙 Δ[1])).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))).1 0 =
        ((lift (SSet.const b) (𝟙 Δ[1])).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))).1 1 := rfl
    exact ite_eq_left_iff.mpr fun h ↦ absurd hfst h
  · exact (SimplexLabel.label_eq_of_not_mono (cylinderEdge loopHomotopyCylinder.{u} b) f hf).trans
      (SimplexLabel.label_eq_of_not_mono
        (edgeLabeling.{u}.σ 0 unique_edgeLabeling_zero.default) f hf).symm

/-- `loopOne` and `loopTwo` are homotopic relative to `∂Δ¹` over `⊤_ SSet` in `edgeLabeling`. -/
theorem isHomotopicRelOver_loopOne_loopTwo :
    IsHomotopicRelOver (terminal.from edgeLabeling.{u})
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopOne.{u})
      (loopOne.{u} ≫ terminal.from edgeLabeling.{u})
      loopOne.{u} loopTwo.{u} :=
  ⟨loopHomotopyCylinder.{u}, ι₀_comp_loopHomotopyCylinder, ι₁_comp_loopHomotopyCylinder,
    terminal.hom_ext _ _, boundary_whiskerRight_comp_loopHomotopyCylinder, fun b ↦ by
      rw [cylinderEdge_loopHomotopyCylinder b]
      exact isFiberEquivalence_σ (terminal.from edgeLabeling.{u})
        unique_edgeLabeling_zero.default⟩

/-- Printed Condition (1) of HTT Definition 2.3.4.1 fails for `edgeLabeling` with `n = 1`. -/
theorem not_condition1_edgeLabeling :
    ¬ (∀ (k : ℕ), (k : ℤ) = 1 → ∀ σ σ' : Δ[k] ⟶ edgeLabeling.{u},
      IsHomotopicRelOver (terminal.from edgeLabeling.{u}) (boundary k).ι
        ((boundary k).ι ≫ σ) (σ ≫ terminal.from edgeLabeling.{u}) σ σ' → σ = σ') := fun h ↦
  loopOne_ne_loopTwo (h 1 rfl loopOne loopTwo isHomotopicRelOver_loopOne_loopTwo)

/-- Every simplicial map from `edgeLabeling` into the nerve of any category identifies
`loopOne` and `loopTwo`. -/
theorem edgeLabeling_map_nerve_eq {E : Type u} [Category.{v} E]
    (f : edgeLabeling.{max u v} ⟶ nerve E) :
    loopOne.{max u v} ≫ f = loopTwo.{max u v} ≫ f :=
  (isNCategory_one_nerve E).eq_of_isHomotopicRelOver 1 rfl _ _
    (by simpa only [Category.assoc] using
      isHomotopicRelOver_map isHomotopicRelOver_loopOne_loopTwo.{max u v} f)

/-- No simplicial map from `edgeLabeling` into the nerve of any category is a monomorphism. -/
theorem not_mono_to_nerve_edgeLabeling {E : Type u} [Category.{v} E]
    (f : edgeLabeling.{max u v} ⟶ nerve E) : ¬ Mono f := fun _ ↦
  loopOne_ne_loopTwo ((cancel_mono f).mp (edgeLabeling_map_nerve_eq f))

/-- The nerve-adjunction unit of `edgeLabeling` is not a monomorphism (it identifies `loopOne`
and `loopTwo`). -/
theorem not_mono_nerveAdjunction_unit_edgeLabeling :
    ¬ Mono (nerveAdjunction.unit.app edgeLabeling.{u}) :=
  not_mono_to_nerve_edgeLabeling (nerveAdjunction.unit.app edgeLabeling.{u})

/-- The nerve-adjunction unit of `edgeLabeling` is not an isomorphism. -/
theorem not_isIso_nerveAdjunction_unit_edgeLabeling :
    ¬ IsIso (nerveAdjunction.unit.app edgeLabeling.{u}) := fun _ ↦
  not_mono_nerveAdjunction_unit_edgeLabeling inferInstance

/-- `edgeLabeling` is not a `1`-category. -/
theorem not_isNCategory_one_edgeLabeling : ¬ IsNCategory 1 edgeLabeling.{u} := fun h ↦
  not_condition1_edgeLabeling h.eq_of_isHomotopicRelOver

/-! ### Combined two-sided independence summary -/

/-- Summary witness for the first direction of independence in HTT Definition 2.3.4.1 /
Proposition 2.3.4.5: there exists a Kan complex (hence ∞-category) satisfying Condition (1) for
`n = 1` (and having nerve-adjunction unit bijective in degrees `0` and `1`), yet violating
Condition (2), failing `IsNCategory 1`, and having non-monomorphic nerve-adjunction unit. -/
theorem exists_kanComplex_condition1_not_condition2 :
    ∃ (X : SSet.{u}), X.KanComplex ∧
      (∀ (k : ℕ), (k : ℤ) = 1 → ∀ σ σ' : Δ[k] ⟶ X,
        IsHomotopicRelOver (terminal.from X) (boundary k).ι
          ((boundary k).ι ≫ σ) (σ ≫ terminal.from X) σ σ' → σ = σ') ∧
      ¬ (∀ (m : ℕ), (1 : ℤ) < m → ∀ σ σ' : Δ[m] ⟶ X,
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ =
          (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ' → σ = σ') ∧
      ¬ IsNCategory 1 X ∧ ¬ Mono (nerveAdjunction.unit.app X) :=
  ⟨triangleLabeling.{u}, inferInstance, triangleLabeling_condition1,
    not_condition2_triangleLabeling, not_isNCategory_one_triangleLabeling,
    not_mono_nerveAdjunction_unit_triangleLabeling⟩

/-- Summary witness for the complementary direction of independence in HTT Definition 2.3.4.1 /
Proposition 2.3.4.5: there exists a Kan complex (hence ∞-category) satisfying Condition (2) for
`n = 1` (indeed with bijective boundary restriction in all degrees `m > 1`), yet violating
Condition (1), failing `IsNCategory 1`, and having non-monomorphic nerve-adjunction unit. -/
theorem exists_kanComplex_condition2_not_condition1 :
    ∃ (Y : SSet.{u}), Y.KanComplex ∧
      (∀ (m : ℕ), (1 : ℤ) < m → ∀ σ σ' : Δ[m] ⟶ Y,
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ =
          (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ' → σ = σ') ∧
      ¬ (∀ (k : ℕ), (k : ℤ) = 1 → ∀ σ σ' : Δ[k] ⟶ Y,
        IsHomotopicRelOver (terminal.from Y) (boundary k).ι
          ((boundary k).ι ≫ σ) (σ ≫ terminal.from Y) σ σ' → σ = σ') ∧
      ¬ IsNCategory 1 Y ∧ ¬ Mono (nerveAdjunction.unit.app Y) :=
  ⟨edgeLabeling.{u}, inferInstance, edgeLabeling_condition2,
    not_condition1_edgeLabeling, not_isNCategory_one_edgeLabeling,
    not_mono_nerveAdjunction_unit_edgeLabeling⟩

end

end HigherToposTheory.NCategoryConditionIndependence
