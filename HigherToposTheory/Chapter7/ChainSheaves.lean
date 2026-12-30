module

public import HigherToposTheory.Chapter1.SubquotientChains
public import HigherToposTheory.Chapter7.StrictCompactOpenSheaves

import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import HigherToposTheory.Chapter5.SpacesCotensorPoints

/-!
# Sheaves of chains on a coherent space

Let `X` be a coherent space and `A` an abelian group. Suppose that a set `p(U)` of simplices is
given for every compact open subset `U` of `X`, where a simplex is a sequence of elements of a fixed
set `T`. The simplicial abelian groups of chains on the sets `p(U)` with coefficients in `A` form a
presheaf (`HigherToposTheory.SequenceChains.chainDiagram`). This file gives conditions under which
it is a sheaf, and under which it shows that `Shv(X)` is not hypercomplete.

The typical case is a simplicial subset `E` of the set of all sequences, with a point `x(σ)` of `X`
for each simplex `σ` of `E`, such that for every open `U` the simplices with points outside `U` form
a simplicial subset `E ∖ U`. Then `p(U)` is the set of simplices with points in `U`, and the value
of the presheaf on `U` is the quotient `A[E] / A[E ∖ U]`.

* `IsChainSheaf`: the sets `p(U)` are compatible with finite unions and intersections of compact
  open subsets.
* `IsChainSheaf.exists_sheaf`: then there is a sheaf of spaces on `X` with the values
  `A[E] / A[E ∖ U]`.
* `IsChainHomotopy`: the condition under which two maps `f, g : T → T`, applied to the vertices,
  give homotopic maps from the chains on one set of simplices to the chains on another.
* `IsChainContraction`: the inclusion of the pair `(E, E ∖ U)` into the pair `(E, E ∖ V)` is
  homotopic to a map with image in `E ∖ V`, by a zigzag of two such homotopies.
* `exists_filler_of_isChainContraction`: then spheres of chains over `U` can be filled over `V`.
* `not_isFinal_chainDiagram`: the chains on a nonempty simplicial subset are not contractible.
* `IsChainSheaf.hypercompletion_ne_top`: if every point `x` in a compact open subset `U` has a
  neighbourhood `V ⊆ U` such that the simplices over `U` can be contracted over `V`, and if `E` is
  not empty, then `Shv(X)` is not hypercomplete.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open TopologicalSpace HomotopicalAlgebra
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

namespace SequenceChains

variable {T : Type}

/-! ### Homotopies -/

/-- Apply `g` to the vertices `σⱼ` with `b j = 1` and `f` to the other vertices. -/
@[expose] def vertexPrism (f g : T → T) {n : SimplexCategoryᵒᵖ}
    (b : Fin (n.unop.len + 1) → Fin 2) (σ : Chain T n) : Chain T n :=
  fun j ↦ if b j = 1 then g (σ j) else f (σ j)

theorem vertexPrism_zero (f g : T → T) {n : SimplexCategoryᵒᵖ} (σ : Chain T n) :
    vertexPrism f g (fun _ ↦ 0) σ = f ∘ σ := funext fun _ ↦ ite_eq_right zero_ne_one

theorem vertexPrism_one (f g : T → T) {n : SimplexCategoryᵒᵖ} (σ : Chain T n) :
    vertexPrism f g (fun _ ↦ 1) σ = g ∘ σ := funext fun _ ↦ ite_eq_left rfl

/-- The condition under which `f` and `g`, applied to the vertices of simplices, induce homotopic
maps from the chains on `p` to the chains on `q`. It says that omitting the simplices outside `p`
and outside `q` is compatible with the faces and degeneracies of the simplices of a prism. -/
@[expose] def IsChainHomotopy (p q : ∀ n, Set (Chain T n)) (f g : T → T) : Prop :=
  ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (b : Fin (m.unop.len + 1) → Fin 2), Monotone b →
    ∀ σ ∈ p m, Chain.map θ (vertexPrism f g b σ) ∈ q n →
      Chain.map θ σ ∈ p n ∧ vertexPrism f g b σ ∈ q m

/-- The simplices in `p` can be contracted in `q`: there is a map `f` which is homotopic to the
identity and to a map `g` which sends no simplex of `p` into `q`. -/
@[expose] def IsChainContraction (p q : ∀ n, Set (Chain T n)) : Prop :=
  ∃ f g : T → T, IsChainHomotopy p q f id ∧ IsChainHomotopy p q f g ∧
    ∀ (n : SimplexCategoryᵒᵖ), ∀ σ ∈ p n, g ∘ σ ∉ q n

/-- The vertices of a simplex of `Δ[1]`. -/
private def edgeVertices {n : SimplexCategoryᵒᵖ} (b : (Δ[1] : SSet.{u}).obj n) :
    Fin (n.unop.len + 1) → Fin 2 := (stdSimplex.objEquiv b).toOrderHom

private theorem monotone_edgeVertices {n : SimplexCategoryᵒᵖ} (b : (Δ[1] : SSet.{u}).obj n) :
    Monotone (edgeVertices b) := (stdSimplex.objEquiv b).toOrderHom.monotone

section Diagram

variable {A : Type u} [AddCommGroup A] {J : Type v} [Category.{w} J] {p : J → ∀ n, Set (Chain T n)}
  {hp : IsChainFamily p} {i j : J} {f g : T → T}

/-- The map from the chains on `p i` to the chains on `p j` which applies `f` to the vertices. -/
private noncomputable def vertexMap (hf : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n), ∀ σ ∈ p i m,
      Chain.map θ (f ∘ σ) ∈ p j n → Chain.map θ σ ∈ p i n ∧ f ∘ σ ∈ p j m) :
    (chainDiagram A p hp).obj i ⟶ (chainDiagram A p hp).obj j where
  app n := TypeCat.ofHom fun c ↦
    (⟨push (p j n) (f ∘ ·) c.1, push_mem _ _⟩ : chains A (p j n))
  naturality m n θ := by
    ext c
    refine Subtype.ext ?_
    exact (push_push (Chain.map θ) (f ∘ ·) c.1 fun σ hσ h ↦
      (hf θ σ (mem_of_mem_support c.2 hσ) h).1).trans
        (push_push (f ∘ ·) (Chain.map θ) c.1 fun σ hσ h ↦
          (hf θ σ (mem_of_mem_support c.2 hσ) h).2).symm

private theorem IsChainHomotopy.left {p q : ∀ n, Set (Chain T n)} (h : IsChainHomotopy p q f g)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ) (hσ : σ ∈ p m) (hf : Chain.map θ (f ∘ σ) ∈ q n) :
    Chain.map θ σ ∈ p n ∧ f ∘ σ ∈ q m := by
  have := h θ (fun _ ↦ 0) monotone_const σ hσ
  rw [vertexPrism_zero] at this
  exact this hf

private theorem IsChainHomotopy.right {p q : ∀ n, Set (Chain T n)} (h : IsChainHomotopy p q f g)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ) (hσ : σ ∈ p m) (hg : Chain.map θ (g ∘ σ) ∈ q n) :
    Chain.map θ σ ∈ p n ∧ g ∘ σ ∈ q m := by
  have := h θ (fun _ ↦ 1) monotone_const σ hσ
  rw [vertexPrism_one] at this
  exact this hg

/-- The prism homotopy. -/
private noncomputable def prismHomotopy (h : IsChainHomotopy (p i) (p j) f g) {K : SSet.{u}}
    (φ : K ⟶ (chainDiagram A p hp).obj i) :
    SSet.Homotopy (φ ≫ vertexMap (hp := hp) h.left) (φ ≫ vertexMap h.right) where
  h :=
    { app n := TypeCat.ofHom fun x ↦
        (⟨push (p j n) (vertexPrism f g (edgeVertices x.2)) (φ.app n x.1).1, push_mem _ _⟩ :
          chains A (p j n))
      naturality m n θ := by
        ext ⟨t, b⟩
        refine Subtype.ext ?_
        have h' : (φ.app n (K.map θ t)).1 = push (p i n) (Chain.map θ) (φ.app m t).1 :=
          congrArg Subtype.val (ConcreteCategory.congr_hom (φ.naturality θ) t)
        change push (p j n) (vertexPrism f g (edgeVertices b ∘ θ.unop.toOrderHom))
            (φ.app n (K.map θ t)).1 =
          push (p j n) (Chain.map θ) (push (p j m) (vertexPrism f g (edgeVertices b)) (φ.app m t).1)
        rw [h']
        exact (push_push (Chain.map θ) (vertexPrism f g (edgeVertices b ∘ θ.unop.toOrderHom)) _
          fun σ hσ h' ↦ (h θ _ (monotone_edgeVertices b) σ
            (mem_of_mem_support (φ.app m t).2 hσ) h').1).trans
          (push_push (vertexPrism f g (edgeVertices b)) (Chain.map θ) _ fun σ hσ h' ↦
            (h θ _ (monotone_edgeVertices b) σ
              (mem_of_mem_support (φ.app m t).2 hσ) h').2).symm }
  h₀ := by
    ext n t
    exact Subtype.ext (push_congr _ _ _ fun σ _ ↦ vertexPrism_zero f g σ)
  h₁ := by
    ext n t
    exact Subtype.ext (push_congr _ _ _ fun σ _ ↦ vertexPrism_one f g σ)
  rel := by
    ext n ⟨⟨t, ht⟩, -⟩
    exact ht.elim

/-- **Spheres of chains can be filled after a contraction.** If the simplices in `p i` can be
contracted in `p j`, then the image in the chains on `p j` of every sphere of chains on `p i` has a
filler. -/
theorem exists_filler_of_isChainContraction (r : i ⟶ j) (h : IsChainContraction (p i) (p j)) {k : ℕ}
    (φ : (∂Δ[k] : SSet.{u}) ⟶ (chainDiagram A p hp).obj i) :
    ∃ l : (Δ[k] : SSet.{u}) ⟶ (chainDiagram A p hp).obj j,
      (SSet.boundary k).ι ≫ l = φ ≫ (chainDiagram A p hp).map r := by
  obtain ⟨f, g, h₁, h₂, h₀⟩ := h
  have := kanComplex_chainDiagram (A := A) (hp := hp) j
  refine (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2 ⟨0, ?_⟩
  have e₁ : φ ≫ vertexMap h₁.right = φ ≫ (chainDiagram A p hp).map r := rfl
  have e₂ : φ ≫ vertexMap (hp := hp) h₂.right =
      SSet.const (0 : ((chainDiagram A p hp).obj j).obj (op ⦋0⦌)) := by
    ext n t
    refine Subtype.ext ((push_eq_zero _ _ fun σ hσ ↦
      h₀ n σ (mem_of_mem_support (φ.app n t).2 hσ)).trans (push_zero _).symm)
  rw [← e₁, ← e₂]
  exact ((simplicialMapClass_eq_iff_homotopy _ _).2 ⟨prismHomotopy h₁ φ⟩).symm.trans
    ((simplicialMapClass_eq_iff_homotopy _ _).2 ⟨prismHomotopy h₂ φ⟩)

/-! ### Chains on a simplicial subset -/

private theorem edgeVertices_boundary {n : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj n)
    (a : Fin (n.unop.len + 1)) : edgeVertices s.val a = edgeVertices s.val 0 := by
  obtain ⟨⟨n⟩⟩ := n
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.prop
  have ha : edgeVertices s.val a ≠ k := fun h ↦ hk ⟨a, h⟩
  have h0 : edgeVertices s.val 0 ≠ k := fun h ↦ hk ⟨0, h⟩
  omega

/-- The pair of vertices of the complex of chains given by the zero chain and by `a` times the
vertex `t`. -/
private noncomputable def zeroSingle {t : T} (ht : ∀ n, (fun _ ↦ t) ∈ p i n) (a : A) :
    (∂Δ[1] : SSet.{u}) ⟶ (chainDiagram A p hp).obj i where
  app n := TypeCat.ofHom fun s ↦
    (⟨if edgeVertices s.val 0 = 1 then .single (fun _ ↦ t) a else 0, fun σ h ↦ by
      classical
      split_ifs
      · exact Finsupp.single_eq_of_ne fun h' ↦ h (h' ▸ ht n)
      · rfl⟩ : chains A (p i n))
  naturality m n θ := by
    ext s
    refine Subtype.ext ?_
    have h : edgeVertices ((∂Δ[1] : SSet.{u}).map θ s).val 0 = edgeVertices s.val 0 :=
      edgeVertices_boundary s _
    change (if edgeVertices ((∂Δ[1] : SSet.{u}).map θ s).val 0 = 1 then _ else _) =
      push (p i n) (Chain.map θ) (if edgeVertices s.val 0 = 1 then _ else _)
    rw [h]
    split_ifs
    · exact (push_single (Chain.map θ) (fun _ ↦ t) a (ht n)).symm
    · exact (push_zero _).symm

/-- **Chains on a nonempty simplicial set are not contractible.** Suppose that `p i` is closed under
faces and degeneracies and contains the constant sequences with the value `t`. Then the sum of the
coefficients shows that the chains on `p i` with nonzero coefficients are not connected. -/
theorem not_isFinal_chainDiagram [Nontrivial A] (t : T) (ht : ∀ n, (fun _ ↦ t) ∈ p i n)
    (hi : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n), ∀ σ ∈ p i m, Chain.map θ σ ∈ p i n) :
    ¬ IsFinal spaces.{u}
      (spaces.ofKan ⟨(chainDiagram A p hp).obj i, kanComplex_chainDiagram i⟩) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨l, hl⟩ := (isFinal_ofKan_iff_forall_boundary _).1 h 1 (zeroSingle ht a)
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hs (s : (Δ[1] : SSet.{u}) _⦋0⦌) : coefficientSum (l.app _ s).1 =
      coefficientSum (l.app _ e).1 := by
    have h : s = (Δ[1] : SSet.{u}).map (stdSimplex.objEquiv s).op e :=
      stdSimplex.objEquiv.injective (Category.comp_id _).symm
    have h' := congrArg Subtype.val (ConcreteCategory.congr_hom
      (l.naturality (stdSimplex.objEquiv s).op) e)
    rw [h]
    exact (congrArg coefficientSum h').trans (coefficientSum_push _ _ fun σ hσ ↦
      hi _ σ (mem_of_mem_support (l.app _ e).2 hσ))
  have hb (i : Fin 2) : ∃ t : (∂Δ[1] : SSet.{u}) _⦋0⦌, edgeVertices t.val 0 = i :=
    ⟨⟨stdSimplex.obj₀Equiv.symm i, (SSet.mem_boundary_iff_notMem_range _).2 ⟨1 - i, by
      rintro ⟨j, hj⟩
      obtain rfl : j = 0 := Fin.eq_zero j
      have : i = 1 - i := (stdSimplex.obj₀Equiv.{u}.apply_symm_apply i).symm.trans hj
      revert this
      clear hj
      revert i
      decide⟩⟩, stdSimplex.obj₀Equiv.{u}.apply_symm_apply i⟩
  obtain ⟨t₀, h₀⟩ := hb 0
  obtain ⟨t₁, h₁⟩ := hb 1
  have hl' (s : (∂Δ[1] : SSet.{u}) _⦋0⦌) : (l.app _ s.val).1 =
      ((zeroSingle (hp := hp) ht a).app _ s).1 :=
    congrArg Subtype.val (ConcreteCategory.congr_hom (congr_app hl _) s)
  have h₂ : ((zeroSingle (hp := hp) ht a).app _ t₀).1 = 0 :=
    ite_eq_right (by rw [h₀]; exact zero_ne_one)
  have h₃ : ((zeroSingle (hp := hp) ht a).app _ t₁).1 = .single (fun _ ↦ t) a := ite_eq_left h₁
  have := (hs t₀.val).trans (hs t₁.val).symm
  rw [hl', hl', h₂, h₃, coefficientSum, coefficientSum, Finsupp.sum_zero_index,
    Finsupp.sum_single_index rfl] at this
  exact ha this.symm

end Diagram

/-! ### Sheaves of chains -/

section Sheaf

variable {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X]

/-- The sets `p U` of simplices over the compact open subsets `U` of `X` define a sheaf of chains:
omitting simplices is a functor, there are no simplices over the empty set, and the simplices over
`U ∪ V` and `U ∩ V` are the union and the intersection of the simplices over `U` and over `V`. -/
structure IsChainSheaf (p : (CompactOpen X)ᵒᵖ → ∀ n, Set (Chain T n)) : Prop where
  isChainFamily : IsChainFamily p
  empty (n) : p (op ⊥) n = ∅
  union (U V : CompactOpen X) (n) : p (op (U ⊔ V)) n = p (op U) n ∪ p (op V) n
  inter (U V : CompactOpen X) (n) : p (op (U ⊓ V)) n = p (op U) n ∩ p (op V) n

variable {p : (CompactOpen X)ᵒᵖ → ∀ n, Set (Chain T n)} (hp : IsChainSheaf p)
  (A : Type u) [AddCommGroup A]

namespace IsChainSheaf

include hp

private theorem isFinal_empty : IsFinal spaces.{u} (spaces.ofKan
    ⟨(chainDiagram A p hp.isChainFamily).obj (op ⊥), kanComplex_chainDiagram _⟩) := by
  refine (isFinal_ofKan_iff_forall_boundary _).2 fun k g ↦ ⟨SSet.const 0, ?_⟩
  ext n t
  have h (σ : Chain T n) : σ ∉ p (op ⊥) n := hp.empty n ▸ Set.notMem_empty σ
  exact Subtype.ext (Finsupp.ext fun σ ↦
    ((push_mem _ _ σ (h σ)).trans ((g.app n t).2 σ (h σ)).symm))

private theorem isPullback (U V : CompactOpen X) :
    let G := chainDiagram A p hp.isChainFamily
    IsPullback (G.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
      (G.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
      (G.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
      (G.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) :=
  isPullback_chainDiagram _ _ _ _ rfl (hp.union U V) (hp.inter U V)

private theorem fibration (U V : CompactOpen X) :
    Fibration ((chainDiagram A p hp.isChainFamily).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) :=
  fibration_chainDiagram_map _ fun n ↦ (hp.inter U V n).trans_subset Set.inter_subset_left

/-- **Sheaves of chains.** There is a sheaf of spaces on `X` whose value on each compact open subset
`U` is the simplicial abelian group of the chains on `p U`. -/
theorem exists_sheaf [PrespectralSpace X] :
    ∃ F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      ∀ U : CompactOpen (ULift.{u + 1} X), sheafValue F U.1 =
        spaces.ofKan ⟨(chainDiagram A p hp.isChainFamily).obj (op (compactOpenLiftIso X U)),
          kanComplex_chainDiagram _⟩ := by
  have : QuasiSeparatedSpace (ULift.{u + 1} X) :=
    Homeomorph.ulift.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace (ULift.{u + 1} X) := Homeomorph.ulift.isOpenEmbedding.prespectralSpace
  obtain ⟨F, hF⟩ := exists_sheafDiagram_eq_strictPresheafDiagram _
    (fun _ ↦ kanComplex_chainDiagram _)
    (isCompactOpenSheaf_strictPresheafDiagram _ _ (hp.isFinal_empty A) (hp.isPullback A)
      (hp.fibration A))
  exact ⟨F, sheafValue_eq_of_strictPresheafDiagram _ _ hF⟩

/-- The sheaf of chains has a contractible value on `U` if the simplices over `U` can be contracted
over `U`. -/
theorem isFinal_of_isChainContraction (U : CompactOpen X)
    (h : IsChainContraction (p (op U)) (p (op U))) : IsFinal spaces.{u} (spaces.ofKan
      ⟨(chainDiagram A p hp.isChainFamily).obj (op U), kanComplex_chainDiagram _⟩) := by
  refine (isFinal_ofKan_iff_forall_boundary _).2 fun k g ↦ ?_
  let G := chainDiagram A p hp.isChainFamily
  obtain ⟨l, hl⟩ := exists_filler_of_isChainContraction (hp := hp.isChainFamily) (𝟙 _) h g
  have h₁ : g ≫ G.map (𝟙 (op U)) = g :=
    (congrArg (g ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  exact ⟨l, hl.trans h₁⟩

/-- **A criterion for a coherent space whose sheaves of spaces are not hypercomplete.** Let the sets
`p U` of simplices over the compact open subsets `U` define a sheaf of chains. Suppose that every
point `x` of `U` has a compact open neighbourhood `V ⊆ U` such that the simplices over `U` can be
contracted over `V`. If the simplices over the whole space form a nonempty simplicial set, then
`Shv(X)` is not hypercomplete. -/
theorem hypercompletion_ne_top [PrespectralSpace X] [CompactSpace X]
    (h : ∀ U : CompactOpen X, ∀ x ∈ U.1, ∃ V ≤ U, x ∈ V.1 ∧
      IsChainContraction (p (op U)) (p (op V)))
    (t : T) (ht : ∀ n, (fun _ ↦ t) ∈ p (op ⟨⊤, isCompact_univ⟩) n)
    (hX : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n), ∀ σ ∈ p (op ⟨⊤, isCompact_univ⟩) m,
      Chain.map θ σ ∈ p (op ⟨⊤, isCompact_univ⟩) n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ≠ ⊤ :=
  hypercompletion_sheavesOfSpace_ne_top_of_strict
    (chainDiagram (ULift.{u} ℤ) p hp.isChainFamily) (fun _ ↦ kanComplex_chainDiagram _)
    (hp.isFinal_empty _) (hp.isPullback _) (hp.fibration _)
    (fun U _ g x hx ↦
      let ⟨V, hV, hxV, hc⟩ := h U x hx
      ⟨V, hV, hxV, exists_filler_of_isChainContraction (homOfLE hV).op hc g⟩)
    (not_isFinal_chainDiagram t ht hX)

end IsChainSheaf

end Sheaf

end SequenceChains

end HigherToposTheory
