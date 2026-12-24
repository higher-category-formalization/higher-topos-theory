module

import HigherToposTheory.Chapter5.PostnikovTowers
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Examples for HTT Definition 5.5.6.23 (`PostnikovTowers`)

Concrete positive and negative witnesses for towers, Postnikov towers, pretowers, Postnikov
pretowers, restriction, equivalence invariance, and convergence:

1. **Positive constant witness (`Δ[0]` and `Δ[1]`)**: every constant tower and constant pretower
   at a discrete (`0`-truncated) object is a Postnikov tower / Postnikov pretower, and Postnikov
   towers converge in `Δ[0]`.
2. **Positive strictly non-constant witness + equivalence transfer (`nerve TwoIso`)**: on the
   contractible two-object indiscrete groupoid `TwoIso` (`a ≠ b`, `a ≅ b`), the terminal map
   `nerve TwoIso ⟶ Δ[0]` is a trivial Kan fibration (hence a categorical equivalence). The
   non-constant tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ nerve TwoIso` sending `0 ↦ a` and `k ↦ b` for
   `k ∈ {1, 2, …, ∞}` satisfies `F(0) ≠ F(1) = F(∞)`, is a **Postnikov tower**, restricts to a
   strictly non-constant **Postnikov pretower** (with every `m ≥ n` transition a `τ≤n`-localization
   morphism), and `nerve TwoIso` has **convergent** Postnikov towers.
3. **Negative witness 1 (non-constant tower on `Δ[1]` failing `0`-truncation at degree `0`)**:
   the tower `failingTower : N(ℤ_{≥ 0}^∞)^op ⟶ Δ[1]` sending `∞ ↦ 0` and every `n : ℕ ↦ 1` has
   every stage `n`-truncated (indeed discrete) and its restriction along
   `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` **is** a Postnikov pretower (constant at `1`), yet
   `failingTower` is **not** a Postnikov tower because `0 → 1` is not a `0`-truncation.
4. **Negative witness 2 (non-constant pretower on `Δ[1]` failing `0`-truncation at `1 → 0`)**:
   the pretower `failingPretower : N(ℤ_{≥ 0})^op ⟶ Δ[1]` sending `0 ↦ 1` and every `n + 1 ↦ 0`
   has every stage discrete, yet is **not** a Postnikov pretower.
-/

open CategoryTheory MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.PostnikovTowers
open scoped Simplicial

namespace HigherToposTheory.Examples.PostnikovTowers

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Helper 1: Contractible two-object groupoid `TwoIso` (`a ≠ b`, `a ≅ b`) -/

inductive TwoIso : Type 0 where
  | a
  | b

local instance : SmallCategory TwoIso where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

local instance : Quiver.IsThin TwoIso := fun _ _ ↦ inferInstanceAs (Subsingleton PUnit)

noncomputable section

abbrev ITwo : SSet.{0} := nerve TwoIso

def twoIsoVertex (x : TwoIso) : ITwo _⦋0⦌ := ComposableArrows.mk₀ x

theorem twoIsoVertex_a_ne_b : twoIsoVertex TwoIso.a ≠ twoIsoVertex TwoIso.b := by
  intro h
  have h0 : (twoIsoVertex TwoIso.a).obj 0 = (twoIsoVertex TwoIso.b).obj 0 :=
    congrArg (fun v : ITwo _⦋0⦌ ↦ v.obj 0) h
  cases h0

theorem mem_boundary_vertex (m : ℕ) (j : Fin (m + 2)) :
    (iv j : (Δ[m + 1] : SSet.{0}) _⦋0⦌) ∈
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  refine ⟨if j = 0 then 1 else 0, ?_⟩
  rintro ⟨k, hk⟩
  have hk0 : k = 0 := Fin.eq_zero k
  subst hk0
  have hval : (iv j : (Δ[m + 1] : SSet.{0}) _⦋0⦌) 0 = j := rfl
  rw [hval] at hk
  split_ifs at hk with hj0
  · rw [hj0] at hk; exact Nat.zero_ne_one (congrArg Fin.val hk)
  · exact hj0 hk

theorem trivialKanFibrations_toPoint_ITwo :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from ITwo) := by
  rw [trivialKanFibrations_iff]
  intro n
  refine ⟨fun {f b} _ ↦ ?_⟩
  cases n with
  | zero =>
    let g : (Δ[0] : SSet.{0}) ⟶ ITwo := SSet.const (twoIsoVertex TwoIso.a)
    refine ⟨⟨{ l := g, fac_left := ?_, fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exfalso
    have hmem := x.property
    rw [SSet.mem_boundary_iff_notMem_range] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact hj ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero j).symm⟩
  | succ m =>
    let objFn : Fin (m + 2) → TwoIso := fun j ↦
      (f.app (op ⦋0⦌) ⟨iv j, mem_boundary_vertex m j⟩).obj 0
    let σ : ITwo _⦋m + 1⦌ :=
      { obj := objFn
        map := fun _ ↦ PUnit.unit
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let l : (Δ[m + 1] : SSet.{0}) ⟶ ITwo := SSet.yonedaEquiv.symm σ
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
    apply SSet.hom_ext; intro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro x
    apply nerve.ext_of_isThin
    funext i
    have h1 : (l.app (op ⦋k⦌) x.val).obj i = objFn (stdSimplex.asOrderHom x.val i) := rfl
    change (l.app (op ⦋k⦌) x.val).obj i = (f.app (op ⦋k⦌) x).obj i
    rw [h1]
    have hpt : (∂Δ[m + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x =
        ⟨iv (stdSimplex.asOrderHom x.val i), mem_boundary_vertex m _⟩ := by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op) x
    have hnat' : (f.app (op ⦋k⦌) x).obj i =
        (f.app (op ⦋0⦌) ((∂Δ[m + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x)).obj 0 :=
      (congrArg (fun v : ITwo _⦋0⦌ ↦ v.obj 0) hnat).symm
    rw [hnat', hpt]

theorem categoricalEquivalences_toPoint_ITwo :
    SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from ITwo) :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_toPoint_ITwo)

theorem simplexConst_comp {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    SimplexCategory.const ⦋0⦌ d i ≫ f = SimplexCategory.const ⦋0⦌ e (f.toOrderHom i) := by
  ext a; fin_cases a; rfl

theorem simplexConst_zero_eq_id (i : Fin (⦋0⦌.len + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := by
  ext a; fin_cases a; exact congrArg Fin.val (Fin.eq_zero i)

def twoIsoOfPoset (x : towerPoset.{0}) : TwoIso :=
  match x with
  | none => TwoIso.b
  | some ⟨0⟩ => TwoIso.a
  | some ⟨_ + 1⟩ => TwoIso.b

/-- A strictly non-constant tower `N(ℤ_{≥ 0}^∞)^op ⟶ nerve TwoIso` sending `0 ↦ a` and
`1, 2, …, ∞ ↦ b`. -/
def nonconstantPostnikovTower : Tower.{0} ITwo where
  app d := TypeCat.ofHom fun x ↦
    { obj := fun i ↦
        twoIsoOfPoset (postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x))
      map := fun _ ↦ PUnit.unit }
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro x
    apply nerve.ext_of_isThin; funext i
    change twoIsoOfPoset (postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ _ i).op
        (towerIndex.{0}.map f x))) =
      twoIsoOfPoset (postnikovIndexVertex (towerIndex.{0}.map
        (SimplexCategory.const ⦋0⦌ _ (f.unop.toOrderHom i)).op x))
    rw [← CategoryTheory.Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp,
      simplexConst_comp]; rfl

theorem nonconstantPostnikovTower_zero :
    nonconstantPostnikovTower.app (op ⦋0⦌) (postnikovNatVertex.{0} 0) = twoIsoVertex TwoIso.a := by
  apply nerve.ext_of_isThin; funext i; fin_cases i
  change twoIsoOfPoset (postnikovIndexVertex
      (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (postnikovNatVertex.{0} 0))) = TwoIso.a
  rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
  change twoIsoOfPoset (postnikovIndexVertex (postnikovNatVertex.{0} 0)) = TwoIso.a
  rw [postnikovIndexVertex_nat]; rfl

theorem nonconstantPostnikovTower_one :
    nonconstantPostnikovTower.app (op ⦋0⦌) (postnikovNatVertex.{0} 1) = twoIsoVertex TwoIso.b := by
  apply nerve.ext_of_isThin; funext i; fin_cases i
  change twoIsoOfPoset (postnikovIndexVertex
      (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (postnikovNatVertex.{0} 1))) = TwoIso.b
  rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
  change twoIsoOfPoset (postnikovIndexVertex (postnikovNatVertex.{0} 1)) = TwoIso.b
  rw [postnikovIndexVertex_nat]; rfl

theorem nonconstantPostnikovTower_top :
    nonconstantPostnikovTower.app (op ⦋0⦌) postnikovTopVertex.{0} = twoIsoVertex TwoIso.b := by
  apply nerve.ext_of_isThin; funext i; fin_cases i
  change twoIsoOfPoset (postnikovIndexVertex
      (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op postnikovTopVertex.{0})) = TwoIso.b
  rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
  change twoIsoOfPoset (postnikovIndexVertex postnikovTopVertex.{0}) = TwoIso.b
  rw [postnikovIndexVertex_top]; rfl

/-! ### Helper 2: Discrete objects of `Δ[1]` and non-localization of `𝟙 Δ[1]` -/

theorem isDiscreteObject_deltaOne (x : (Δ[1] : SSet.{0}) _⦋0⦌) :
    IsDiscreteObject x := by
  refine isTruncatedObject_iff_exists_boundary_extension.2 fun m hm f _ ↦ ?_
  have hm2 : 2 ≤ m := by omega
  let objFn : Fin (m + 2) → Fin 2 := fun j ↦
    stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) ⟨iv j, mem_boundary_vertex m j⟩)
  have hmono : Monotone objFn := by
    intro i j hij
    have hmiss : ∃ r : Fin (m + 2), r ≠ i ∧ r ≠ j := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin (m + 2))) ⊆ {i, j} := by
        intro r _
        by_cases hri : r = i
        · simp [hri]
        · simp [h r hri]
      have hcard : Fintype.card (Fin (m + 2)) ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨r, hri, hrj⟩ := hmiss
    let u : (Δ[1] : SSet.{0}) ⟶ ∂Δ[m + 1] :=
      Subcomplex.lift (stdSimplex.map (SimplexCategory.mkOfLe i j hij)) (by
        rintro ⟨⟨k⟩⟩ _ ⟨y, rfl⟩
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨r, ?_⟩
        rintro ⟨a, ha⟩
        have hmem : (SimplexCategory.mkOfLe i j hij).toOrderHom (stdSimplex.asOrderHom y a) = r := ha
        generalize stdSimplex.asOrderHom y a = b at hmem
        fin_cases b
        · exact hri hmem.symm
        · exact hrj hmem.symm)
    let e := stdSimplex.asOrderHom (SSet.yonedaEquiv (u ≫ f))
    have hpt0 : u.app (op ⦋0⦌) (iv 0) = ⟨iv i, mem_boundary_vertex m i⟩ := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
    have hpt1 : u.app (op ⦋0⦌) (iv 1) = ⟨iv j, mem_boundary_vertex m j⟩ := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
    have he0 : e 0 = objFn i := by
      have h1 := stdSimplex.yonedaEquiv_δ_comp (u ≫ f) (1 : Fin 2)
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
      have h2 : e 0 = stdSimplex.obj₀Equiv ((u ≫ f).app (op ⦋0⦌) (iv 0)) :=
        (congrArg stdSimplex.obj₀Equiv h1).symm
      rw [h2]
      exact congrArg (fun z ↦ stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) z)) hpt0
    have he1 : e 1 = objFn j := by
      have h1 := stdSimplex.yonedaEquiv_δ_comp (u ≫ f) (0 : Fin 2)
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
      have h2 : e 1 = stdSimplex.obj₀Equiv ((u ≫ f).app (op ⦋0⦌) (iv 1)) :=
        (congrArg stdSimplex.obj₀Equiv h1).symm
      rw [h2]
      exact congrArg (fun z ↦ stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) z)) hpt1
    rw [← he0, ← he1]
    exact e.monotone (by decide : (0 : Fin 2) ≤ 1)
  let g : (Δ[m + 1] : SSet.{0}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.Hom.mk ⟨objFn, hmono⟩)
  refine ⟨g, ?_⟩
  apply SSet.hom_ext; intro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro y
  apply stdSimplex.objEquiv.injective
  ext i
  change ((stdSimplex.objEquiv (g.app (op ⦋k⦌) y.val)).toOrderHom i : ℕ) =
    ((stdSimplex.objEquiv (f.app (op ⦋k⦌) y)).toOrderHom i : ℕ)
  congr 1
  have h1 : (stdSimplex.objEquiv (g.app (op ⦋k⦌) y.val)).toOrderHom i =
      objFn (stdSimplex.asOrderHom y.val i) := rfl
  rw [h1]
  have hpt : (∂Δ[m + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op y =
      ⟨iv (stdSimplex.asOrderHom y.val i), mem_boundary_vertex m _⟩ := by
    apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
  have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op) y
  have hnat' : (stdSimplex.objEquiv (f.app (op ⦋k⦌) y)).toOrderHom i =
      stdSimplex.obj₀Equiv (f.app (op ⦋0⦌)
        ((∂Δ[m + 1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op y)) :=
    (congrArg stdSimplex.obj₀Equiv hnat).symm
  rw [hnat', hpt]

theorem not_isLocalizationMorphism_id_deltaOne :
    ¬ IsLocalizationMorphism (truncatedObjectProperty (0 : ℤ) (Δ[1] : SSet.{0}))
        (𝟙 (Δ[1] : SSet.{0})) := by
  intro hloc
  let e : Edge (iv 0 : (Δ[1] : SSet.{0}) _⦋0⦌) (iv 1 : (Δ[1] : SSet.{0}) _⦋0⦌) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
      (by apply stdSimplex.obj₀Equiv.injective; rfl)
      (by apply stdSimplex.obj₀Equiv.injective; rfl)
  have he : SSet.yonedaEquiv.symm e.edge = 𝟙 (Δ[1] : SSet.{0}) := Equiv.symm_apply_apply _ _
  have hbij := IsLocalizationMorphism.bijective_homMk_comp (P := truncatedObjectProperty 0 (Δ[1] : SSet.{0}))
    (e := e) (he.symm ▸ hloc) (isDiscreteObject_deltaOne (iv 0))
  obtain ⟨s, _⟩ := hbij.2 (𝟙 (SSet.HomotopyCategory.mk (iv 0 : (Δ[1] : SSet.{0}) _⦋0⦌)))
  obtain ⟨k, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom s
  have hmono : (stdSimplex.asOrderHom k.edge) 0 ≤ (stdSimplex.asOrderHom k.edge) 1 :=
    (stdSimplex.asOrderHom k.edge).monotone (by decide : (0 : Fin 2) ≤ 1)
  have hsrc : (stdSimplex.asOrderHom k.edge) 0 = (1 : Fin 2) :=
    congrArg stdSimplex.obj₀Equiv k.src_eq
  have htgt : (stdSimplex.asOrderHom k.edge) 1 = (0 : Fin 2) :=
    congrArg stdSimplex.obj₀Equiv k.tgt_eq
  rw [hsrc, htgt] at hmono
  exact absurd hmono (by decide)

/-! ### Helper 3: Non-constant tower and pretower on `Δ[1]` failing `0`-truncation -/

theorem towerIndex_vertex_antitone {d : SimplexCategoryᵒᵖ} (x : towerIndex.{0}.obj d)
    {i j : Fin (d.unop.len + 1)} (hij : i ≤ j) :
    postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x) ≤
      postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) := by
  let e : (Δ[1] : SSet.{0}) ⟶ towerIndex.{0} :=
    SSet.yonedaEquiv.symm (towerIndex.{0}.map (SimplexCategory.mkOfLe i j hij).op x)
  obtain ⟨b, a, hba, he⟩ := eq_postnikovIndexEdge e
  have hv0 : e.app (op ⦋0⦌) (iv 0) =
      towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x := by
    have h1 := stdSimplex.yonedaEquiv_δ_comp e (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
    dsimp only [e] at h1
    rw [Equiv.apply_symm_apply] at h1
    change e.app (op ⦋0⦌) (iv 0) = _
    rw [h1]
    change towerIndex.{0}.map (SimplexCategory.δ (1 : Fin 2)).op
        (towerIndex.{0}.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun u : ⦋0⦌ ⟶ d.unop ↦ towerIndex.{0}.map u.op x)
      (by ext t; fin_cases t; rfl)
  have hv1 : e.app (op ⦋0⦌) (iv 1) =
      towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x := by
    have h1 := stdSimplex.yonedaEquiv_δ_comp e (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
    dsimp only [e] at h1
    rw [Equiv.apply_symm_apply] at h1
    change e.app (op ⦋0⦌) (iv 1) = _
    rw [h1]
    change towerIndex.{0}.map (SimplexCategory.δ (0 : Fin 2)).op
        (towerIndex.{0}.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun u : ⦋0⦌ ⟶ d.unop ↦ towerIndex.{0}.map u.op x)
      (by ext t; fin_cases t; rfl)
  have h0 : postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) = a := by
    rw [← hv0, he, postnikovIndexEdge_zero, postnikovIndexVertex_of]
  have h1 : postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x) = b := by
    rw [← hv1, he, postnikovIndexEdge_one, postnikovIndexVertex_of]
  rw [h0, h1]
  exact hba

theorem pretowerIndex_vertex_antitone {d : SimplexCategoryᵒᵖ} (x : pretowerIndex.{0}.obj d)
    {i j : Fin (d.unop.len + 1)} (hij : i ≤ j) :
    pretowerIndexVertexVal (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x) ≤
      pretowerIndexVertexVal (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) := by
  let e : (Δ[1] : SSet.{0}) ⟶ pretowerIndex.{0} :=
    SSet.yonedaEquiv.symm (pretowerIndex.{0}.map (SimplexCategory.mkOfLe i j hij).op x)
  obtain ⟨n, m, hnm, he⟩ := eq_pretowerIndexEdge e
  have hv0 : e.app (op ⦋0⦌) (iv 0) =
      pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x := by
    have h1 := stdSimplex.yonedaEquiv_δ_comp e (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
    dsimp only [e] at h1
    rw [Equiv.apply_symm_apply] at h1
    change e.app (op ⦋0⦌) (iv 0) = _
    rw [h1]
    change pretowerIndex.{0}.map (SimplexCategory.δ (1 : Fin 2)).op
        (pretowerIndex.{0}.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun u : ⦋0⦌ ⟶ d.unop ↦ pretowerIndex.{0}.map u.op x)
      (by ext t; fin_cases t; rfl)
  have hv1 : e.app (op ⦋0⦌) (iv 1) =
      pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x := by
    have h1 := stdSimplex.yonedaEquiv_δ_comp e (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1
    dsimp only [e] at h1
    rw [Equiv.apply_symm_apply] at h1
    change e.app (op ⦋0⦌) (iv 1) = _
    rw [h1]
    change pretowerIndex.{0}.map (SimplexCategory.δ (0 : Fin 2)).op
        (pretowerIndex.{0}.map (SimplexCategory.mkOfLe i j hij).op x) = _
    rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun u : ⦋0⦌ ⟶ d.unop ↦ pretowerIndex.{0}.map u.op x)
      (by ext t; fin_cases t; rfl)
  have h0 : pretowerIndexVertexVal (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) = m := by
    rw [← hv0, he, pretowerIndexEdge_zero, pretowerIndexVertexVal_of]
  have h1 : pretowerIndexVertexVal (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x) = n := by
    rw [← hv1, he, pretowerIndexEdge_one, pretowerIndexVertexVal_of]
  rw [h0, h1]
  exact hnm

def finTwoOfTower (x : towerPoset.{0}) : Fin 2 :=
  match x with
  | none => 0
  | some _ => 1

/-- Direct simplicial map `N(ℤ_{≥ 0}^∞)^op ⟶ Δ[1]` sending `∞ ↦ 0` and every `n : ℕ ↦ 1`. -/
def failingTower : Tower.{0} (Δ[1] : SSet.{0}) where
  app d := TypeCat.ofHom fun x ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ finTwoOfTower (postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)),
       by
        intro i j hij
        dsimp only
        have hle := towerIndex_vertex_antitone x hij
        cases h1 : postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) <;>
          cases h2 : postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x)
        · exact le_rfl
        · exact Fin.zero_le _
        · rw [h1, h2] at hle
          exact absurd (le_antisymm le_top hle) WithTop.coe_ne_top
        · exact le_rfl⟩)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.objEquiv.injective
    ext i
    change (finTwoOfTower (postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ _ i).op
        (towerIndex.{0}.map f x))) : ℕ) =
      (finTwoOfTower (postnikovIndexVertex (towerIndex.{0}.map
        (SimplexCategory.const ⦋0⦌ _ (f.unop.toOrderHom i)).op x)) : ℕ)
    rw [← CategoryTheory.Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp,
      simplexConst_comp]; rfl

theorem deltaOne_eq_id_of_vertices (f : (Δ[1] : SSet.{0}) ⟶ Δ[1])
    (h0 : f.app (op ⦋0⦌) (iv 0) = iv 0) (h1 : f.app (op ⦋0⦌) (iv 1) = iv 1) :
    f = 𝟙 (Δ[1] : SSet.{0}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  · have h := stdSimplex.yonedaEquiv_δ_comp f (1 : Fin 2)
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    have he0 : (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0 =
        stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (iv 0)) :=
      (congrArg stdSimplex.obj₀Equiv h).symm
    change ((stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0 : ℕ) = 0
    rw [he0, h0]; rfl
  · have h := stdSimplex.yonedaEquiv_δ_comp f (0 : Fin 2)
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    have he1 : (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 1 =
        stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (iv 1)) :=
      (congrArg stdSimplex.obj₀Equiv h).symm
    change ((stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 1 : ℕ) = 1
    rw [he1, h1]; rfl

theorem failingTower_topToNat_zero :
    postnikovTopToNatEdge.{0} 0 ≫ failingTower = 𝟙 (Δ[1] : SSet.{0}) := by
  apply deltaOne_eq_id_of_vertices
  · change failingTower.app (op ⦋0⦌) ((postnikovTopToNatEdge.{0} 0).app (op ⦋0⦌) (iv 0)) = iv 0
    have h0 : (postnikovTopToNatEdge.{0} 0).app (op ⦋0⦌) (iv 0) = postnikovTopVertex.{0} :=
      postnikovIndexEdge_zero _
    rw [h0]
    apply stdSimplex.obj₀Equiv.injective
    change finTwoOfTower (postnikovIndexVertex
        (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op postnikovTopVertex.{0})) = 0
    rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
    change finTwoOfTower (postnikovIndexVertex postnikovTopVertex.{0}) = 0
    rw [postnikovIndexVertex_top]; rfl
  · change failingTower.app (op ⦋0⦌) ((postnikovTopToNatEdge.{0} 0).app (op ⦋0⦌) (iv 1)) = iv 1
    have h1 : (postnikovTopToNatEdge.{0} 0).app (op ⦋0⦌) (iv 1) = postnikovNatVertex.{0} 0 :=
      postnikovIndexEdge_one _
    rw [h1]
    apply stdSimplex.obj₀Equiv.injective
    change finTwoOfTower (postnikovIndexVertex
        (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (postnikovNatVertex.{0} 0))) = 1
    rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
    change finTwoOfTower (postnikovIndexVertex (postnikovNatVertex.{0} 0)) = 1
    rw [postnikovIndexVertex_nat]; rfl

theorem failingTower_restrict_eq_const :
    pretowerIndexIncl.{0} ≫ failingTower = SSet.const (iv 1 : (Δ[1] : SSet.{0}) _⦋0⦌) := by
  apply SSet.hom_ext; intro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.objEquiv.injective
  ext i
  change (finTwoOfTower (postnikovIndexVertex (towerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op
      (pretowerIndexIncl.{0}.app (op ⦋k⦌) x))) : ℕ) = 1
  have hnat := ConcreteCategory.congr_hom
    (pretowerIndexIncl.{0}.naturality (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op) x
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [← hnat]
  let v := pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op x
  have hv : v = pretowerIndexVertex.{0} (pretowerIndexVertexVal v) :=
    pretowerIndexVertexVal_eq_iff.1 rfl
  change (finTwoOfTower (postnikovIndexVertex (pretowerIndexIncl.{0}.app (op ⦋0⦌) v)) : ℕ) = 1
  rw [hv, pretowerIndexIncl_app_vertex, postnikovIndexVertex_nat]; rfl

def finTwoOfPretower (n : ℕ) : Fin 2 :=
  match n with
  | 0 => 1
  | _ + 1 => 0

/-- Direct simplicial map `N(ℤ_{≥ 0})^op ⟶ Δ[1]` sending `0 ↦ 1` and every `n + 1 ↦ 0`. -/
def failingPretower : Pretower.{0} (Δ[1] : SSet.{0}) where
  app d := TypeCat.ofHom fun x ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ finTwoOfPretower (pretowerIndexVertexVal
          (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)),
       by
        intro i j hij
        dsimp only
        have hle := pretowerIndex_vertex_antitone x hij
        cases h1 : pretowerIndexVertexVal
            (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) <;>
          cases h2 : pretowerIndexVertexVal
            (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ d.unop j).op x)
        · exact le_rfl
        · rw [h1, h2] at hle; omega
        · exact Fin.zero_le _
        · exact le_rfl⟩)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.objEquiv.injective
    ext i
    change (finTwoOfPretower (pretowerIndexVertexVal (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ _ i).op
        (pretowerIndex.{0}.map f x))) : ℕ) =
      (finTwoOfPretower (pretowerIndexVertexVal (pretowerIndex.{0}.map
        (SimplexCategory.const ⦋0⦌ _ (f.unop.toOrderHom i)).op x)) : ℕ)
    rw [← CategoryTheory.Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp,
      simplexConst_comp]; rfl

theorem failingPretower_succ_zero :
    pretowerSuccEdge.{0} 0 ≫ failingPretower = 𝟙 (Δ[1] : SSet.{0}) := by
  apply deltaOne_eq_id_of_vertices
  · change failingPretower.app (op ⦋0⦌) ((pretowerSuccEdge.{0} 0).app (op ⦋0⦌) (iv 0)) = iv 0
    have h0 : (pretowerSuccEdge.{0} 0).app (op ⦋0⦌) (iv 0) = pretowerIndexVertex.{0} 1 :=
      pretowerIndexEdge_zero _
    rw [h0]
    apply stdSimplex.obj₀Equiv.injective
    change finTwoOfPretower (pretowerIndexVertexVal
        (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (pretowerIndexVertex.{0} 1))) = 0
    rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
    change finTwoOfPretower (pretowerIndexVertexVal (pretowerIndexVertex.{0} 1)) = 0
    rw [pretowerIndexVertexVal_of]; rfl
  · change failingPretower.app (op ⦋0⦌) ((pretowerSuccEdge.{0} 0).app (op ⦋0⦌) (iv 1)) = iv 1
    have h1 : (pretowerSuccEdge.{0} 0).app (op ⦋0⦌) (iv 1) = pretowerIndexVertex.{0} 0 :=
      pretowerIndexEdge_one _
    rw [h1]
    apply stdSimplex.obj₀Equiv.injective
    change finTwoOfPretower (pretowerIndexVertexVal
        (pretowerIndex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (pretowerIndexVertex.{0} 0))) = 1
    rw [simplexConst_zero_eq_id, op_id, CategoryTheory.Functor.map_id]
    change finTwoOfPretower (pretowerIndexVertexVal (pretowerIndexVertex.{0} 0)) = 1
    rw [pretowerIndexVertexVal_of]; rfl

/-! ### Example Witnesses -/

/-- **Positive witness 1**: Constant towers and constant pretowers at discrete objects (`Δ[0]` and
both vertices of `Δ[1]`) are Postnikov towers and Postnikov pretowers, and Postnikov towers
converge in `Δ[0]`. -/
example :
    IsPostnikovTower (SSet.const (iv 0 : (Δ[0] : SSet.{0}) _⦋0⦌) : Tower (Δ[0] : SSet.{0})) ∧
    IsPostnikovPretower (SSet.const (iv 0 : (Δ[0] : SSet.{0}) _⦋0⦌) : Pretower (Δ[0] : SSet.{0})) ∧
    IsPostnikovTower (SSet.const (iv 0 : (Δ[1] : SSet.{0}) _⦋0⦌) : Tower (Δ[1] : SSet.{0})) ∧
    IsPostnikovPretower (SSet.const (iv 1 : (Δ[1] : SSet.{0}) _⦋0⦌) : Pretower (Δ[1] : SSet.{0})) ∧
    HasConvergentPostnikovTowers (Δ[0] : SSet.{0}) :=
  ⟨(isPostnikovTower_const_iff (iv 0 : (Δ[0] : SSet.{0}) _⦋0⦌)).2
      (isTruncatedObject_iff_exists_boundary_extension.2 fun _ _ _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩),
   (isPostnikovPretower_const_iff (iv 0 : (Δ[0] : SSet.{0}) _⦋0⦌)).2
      (isTruncatedObject_iff_exists_boundary_extension.2 fun _ _ _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩),
   (isPostnikovTower_const_iff (iv 0 : (Δ[1] : SSet.{0}) _⦋0⦌)).2 (isDiscreteObject_deltaOne (iv 0)),
   (isPostnikovPretower_const_iff (iv 1 : (Δ[1] : SSet.{0}) _⦋0⦌)).2 (isDiscreteObject_deltaOne (iv 1)),
   hasConvergentPostnikovTowers_point⟩

/-- **Positive witness 2 (strictly non-constant Postnikov tower, pretower, and convergence)**:
On `ITwo = nerve TwoIso`, `nonconstantPostnikovTower` is strictly non-constant
(`F(0) = a ≠ b = F(1) = F(∞)`), is a Postnikov tower, restricts to a Postnikov pretower where
every transition `m → n` (`n ≤ m`) is a `τ≤n`-localization morphism, and `ITwo` has convergent
Postnikov towers by categorical-equivalence invariance. -/
example :
    IsPostnikovTower nonconstantPostnikovTower ∧
    nonconstantPostnikovTower.app (op ⦋0⦌) (postnikovNatVertex.{0} 0) ≠
      nonconstantPostnikovTower.app (op ⦋0⦌) (postnikovNatVertex.{0} 1) ∧
    nonconstantPostnikovTower.app (op ⦋0⦌) (postnikovNatVertex.{0} 0) ≠
      nonconstantPostnikovTower.app (op ⦋0⦌) postnikovTopVertex.{0} ∧
    IsPostnikovPretower (pretowerIndexIncl.{0} ≫ nonconstantPostnikovTower) ∧
    (∀ {n m : ℕ} (h : n ≤ m),
      IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) ITwo)
        (pretowerIndexEdge.{0} h ≫ pretowerIndexIncl.{0} ≫ nonconstantPostnikovTower)) ∧
    HasConvergentPostnikovTowers ITwo := by
  have hTower : PostnikovTowers.IsPostnikovTower nonconstantPostnikovTower := by
    rw [← isPostnikovTower_comp_iff_of_categoricalEquivalence categoricalEquivalences_toPoint_ITwo]
    have hEq : nonconstantPostnikovTower ≫ stdSimplex.isTerminalObj₀.from ITwo =
        SSet.const (iv 0 : (Δ[0] : SSet.{0}) _⦋0⦌) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq, isPostnikovTower_const_iff]
    exact isTruncatedObject_iff_exists_boundary_extension.2 fun _ _ _ _ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hPretower : IsPostnikovPretower (pretowerIndexIncl.{0} ≫ nonconstantPostnikovTower) :=
    PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hTower
  refine ⟨hTower, ?_, ?_, hPretower, (isPostnikovPretower_iff_forall_le _).1 hPretower,
    (hasConvergentPostnikovTowers_iff_of_categoricalEquivalence
      categoricalEquivalences_toPoint_ITwo).2 hasConvergentPostnikovTowers_point⟩
  · rw [nonconstantPostnikovTower_zero, nonconstantPostnikovTower_one]
    exact twoIsoVertex_a_ne_b
  · rw [nonconstantPostnikovTower_zero, nonconstantPostnikovTower_top]
    exact twoIsoVertex_a_ne_b

/-- **Negative witness 1 (non-constant tower failing `0`-truncation at degree `0`)**:
Every stage of `failingTower : N(ℤ_{≥ 0}^∞)^op ⟶ Δ[1]` is `n`-truncated (indeed discrete) and its
restriction along `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` **is** a Postnikov pretower, yet
`failingTower` is **not** a Postnikov tower. -/
example :
    (∀ n : ℕ, IsTruncatedObject (n : ℤ) (failingTower.app (op ⦋0⦌) (postnikovNatVertex.{0} n))) ∧
    IsPostnikovPretower (pretowerIndexIncl.{0} ≫ failingTower) ∧
    ¬ IsPostnikovTower failingTower := by
  refine ⟨fun n ↦ IsTruncatedObject.mono (Int.natCast_nonneg n) (isDiscreteObject_deltaOne _),
    ?_, ?_⟩
  · rw [failingTower_restrict_eq_const, isPostnikovPretower_const_iff]
    exact isDiscreteObject_deltaOne (iv 1)
  · intro h
    have h0 := h 0
    rw [failingTower_topToNat_zero] at h0
    exact not_isLocalizationMorphism_id_deltaOne h0

/-- **Negative witness 2 (non-constant pretower failing `0`-truncation at `1 → 0`)**:
Every stage of `failingPretower : N(ℤ_{≥ 0})^op ⟶ Δ[1]` is `n`-truncated (indeed discrete), yet
`failingPretower` is **not** a Postnikov pretower. -/
example :
    (∀ n : ℕ, IsTruncatedObject (n : ℤ) (failingPretower.app (op ⦋0⦌) (pretowerIndexVertex.{0} n))) ∧
    ¬ IsPostnikovPretower failingPretower := by
  refine ⟨fun n ↦ IsTruncatedObject.mono (Int.natCast_nonneg n) (isDiscreteObject_deltaOne _), ?_⟩
  intro h
  have h0 := h 0
  rw [failingPretower_succ_zero] at h0
  exact not_isLocalizationMorphism_id_deltaOne h0

end

end HigherToposTheory.Examples.PostnikovTowers
