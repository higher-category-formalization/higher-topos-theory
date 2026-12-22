module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finsupp.Basic

import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Chains on locally closed sets of simplices

Let `T` be a set. The simplicial set `E` with the vertices `T` and exactly one simplex for each
sequence `σ₀, …, σₙ` of vertices is contractible. Let `A` be an abelian group. We consider diagrams
of simplicial abelian groups which are given by sets of simplices of `E`.

Let `p` be a set of simplices of `E` which is the difference of two simplicial subsets. The chains
on `p` with coefficients in `A` form a simplicial abelian group, a subquotient of `A[E]`: a face of
a simplex in `p` is omitted if it does not belong to `p`. More generally, we consider a family of
such sets indexed by the objects of a category `J`, with the condition `IsChainFamily` that says
when omitting simplices is a functor on `J` (`chainDiagram`).

## Main results

* `kanComplex_chainDiagram`: the values are Kan complexes.
* `fibration_chainDiagram_map`: a map of the diagram is a Kan fibration if the set of simplices gets
  smaller.
* `isPullback_chainDiagram`: a square which corresponds to a union `p ∪ q` and the intersection
  `p ∩ q` is a pullback square.
* `nonempty_isColimit_chainDiagram`: a filtered union of sets of simplices corresponds to a colimit.
* `coefficientSum_push`: a map of the diagram which omits nothing preserves the sum of
  the coefficients.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

namespace SequenceChains

/-- The simplices of the simplicial set with the vertices `T` and with exactly one simplex for each
sequence of vertices. -/
abbrev Chain (T : Type) (n : SimplexCategoryᵒᵖ) : Type := Fin (n.unop.len + 1) → T

variable {T : Type}

/-- The structure maps on sequences of vertices. -/
abbrev Chain.map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (σ : Chain T m) : Chain T n :=
  σ ∘ θ.unop.toOrderHom

variable {A : Type u} [AddCommGroup A] {k m n : SimplexCategoryᵒᵖ}

/-- The finite linear combinations of the members of `p`. -/
def chains (A : Type u) [AddCommGroup A] (p : Set (Chain T n)) : AddSubgroup (Chain T n →₀ A) where
  carrier := {c | ∀ σ, σ ∉ p → c σ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb σ hσ := by rw [Finsupp.add_apply, ha σ hσ, hb σ hσ, add_zero]
  neg_mem' ha σ hσ := by rw [Finsupp.neg_apply, ha σ hσ, neg_zero]

theorem mem_of_mem_support {p : Set (Chain T n)} {c : Chain T n →₀ A} (hc : c ∈ chains A p)
    {σ : Chain T n} (hσ : σ ∈ c.support) : σ ∈ p := by
  by_contra h
  exact Finsupp.mem_support_iff.1 hσ (hc σ h)

/-- Apply `f` to the simplices in a linear combination and omit those which do not belong to `p`. -/
def push (p : Set (Chain T n)) (f : Chain T m → Chain T n) (c : Chain T m →₀ A) : Chain T n →₀ A :=
  @Finsupp.filter _ _ _ (· ∈ p) (fun _ ↦ Classical.propDecidable _) (c.mapDomain f)

variable {p : Set (Chain T n)} {q : Set (Chain T m)}

theorem push_add (f : Chain T m → Chain T n) (c d : Chain T m →₀ A) :
    push p f (c + d) = push p f c + push p f d := by
  rw [push, push, push, Finsupp.mapDomain_add]
  exact @Finsupp.filter_add _ _ _ _ (_) _ _

theorem push_zero (f : Chain T m → Chain T n) : push p f (0 : Chain T m →₀ A) = 0 := by
  rw [push, Finsupp.mapDomain_zero, Finsupp.filter_zero]

theorem push_single (f : Chain T m → Chain T n) (σ : Chain T m) (a : A) (h : f σ ∈ p) :
    push p f (.single σ a) = .single (f σ) a := by
  classical
  rw [push, Finsupp.mapDomain_single, Finsupp.filter_single_of_pos (· ∈ p) h]

theorem push_single_of_notMem (f : Chain T m → Chain T n) (σ : Chain T m) (a : A)
    (h : f σ ∉ p) : push p f (.single σ a) = 0 := by
  classical
  rw [push, Finsupp.mapDomain_single, Finsupp.filter_single_of_neg (· ∈ p) h]

theorem push_mem (f : Chain T m → Chain T n) (c : Chain T m →₀ A) :
    push p f c ∈ chains A p := fun _ h ↦ by
  classical
  exact Finsupp.filter_apply_neg (· ∈ p) _ h

/-- Two consecutive pushes may be combined if the simplices omitted after the first do not
contribute to the second. The condition is only needed for the simplices which occur. -/
theorem push_push (f : Chain T k → Chain T m) (g : Chain T m → Chain T n) (c : Chain T k →₀ A)
    (h : ∀ σ ∈ c.support, g (f σ) ∈ p → f σ ∈ q) :
    push p g (push q f c) = push p (g ∘ f) c := by
  classical
  induction c using Finsupp.induction with
  | zero => simp only [push_zero]
  | single_add σ a c hσ ha ih =>
    have hs : ∀ τ, τ = σ ∨ τ ∈ c.support → τ ∈ (Finsupp.single σ a + c).support := by
      rintro τ hτ
      rw [Finsupp.support_single_add hσ ha, Finset.mem_cons]
      exact hτ
    rw [push_add, push_add, push_add, ih fun τ hτ ↦ h τ (hs τ (.inr hτ))]
    congr 1
    by_cases hW : g (f σ) ∈ p
    · rw [push_single _ _ _ (h σ (hs σ (.inl rfl)) hW), push_single _ _ _ hW,
        push_single (g ∘ f) _ _ hW]
      rfl
    · rw [push_single_of_notMem (g ∘ f) _ _ hW]
      by_cases hV : f σ ∈ q
      · rw [push_single _ _ _ hV, push_single_of_notMem _ _ _ hW]
      · rw [push_single_of_notMem _ _ _ hV, push_zero]

theorem push_congr (f g : Chain T m → Chain T n) (c : Chain T m →₀ A)
    (h : ∀ σ ∈ c.support, f σ = g σ) : push p f c = push p g c := by
  rw [push, push, Finsupp.mapDomain_congr h]

theorem exists_of_mem_support_push (f : Chain T m → Chain T n) (c : Chain T m →₀ A) {τ : Chain T n}
    (hτ : τ ∈ (push p f c).support) : ∃ σ ∈ c.support, f σ = τ ∧ τ ∈ p := by
  classical
  have h : τ ∈ p := mem_of_mem_support (push_mem f c) hτ
  rw [Finsupp.mem_support_iff, push, Finsupp.filter_apply_pos (· ∈ p) _ h,
    ← Finsupp.mem_support_iff] at hτ
  obtain ⟨σ, hσ, hτ⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact ⟨σ, hσ, hτ, h⟩

theorem push_eq_zero (f : Chain T m → Chain T n) (c : Chain T m →₀ A)
    (h : ∀ σ ∈ c.support, f σ ∉ p) : push p f c = 0 := by
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun τ hτ ↦ ?_)
  obtain ⟨σ, hσ, rfl, hV⟩ := exists_of_mem_support_push f c hτ
  exact h σ hσ hV

theorem push_id_apply (c : Chain T n →₀ A) (σ : Chain T n) (h : σ ∈ p) :
    push p id c σ = c σ := by
  classical
  rw [push, Finsupp.filter_apply_pos (· ∈ p) _ h, Finsupp.mapDomain_id]

theorem push_id {c : Chain T n →₀ A} (hc : c ∈ chains A p) : push p id c = c := by
  ext σ
  by_cases h : σ ∈ p
  · exact push_id_apply c σ h
  · rw [push_mem _ _ σ h, hc σ h]

/-- The sum of the coefficients. -/
def coefficientSum (c : Chain T m →₀ A) : A := c.sum fun _ a ↦ a

theorem coefficientSum_push (f : Chain T m → Chain T n) (c : Chain T m →₀ A)
    (h : ∀ σ ∈ c.support, f σ ∈ p) : coefficientSum (push p f c) = coefficientSum c := by
  classical
  have h : push p f c = c.mapDomain f := by
    refine (Finsupp.filter_eq_self_iff (· ∈ p) _).2 fun τ hτ ↦ ?_
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hτ))
    exact h σ hσ
  rw [h, coefficientSum, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl]
  rfl

/-! ### Diagrams of chains -/

variable {J : Type v} [Category.{w} J]

/-- The conditions on a family of sets of simplices indexed by the objects of a category `J` under
which omitting simplices defines a functor. In the first condition, `θ'(θ(σ))` is a face or
degeneration of a face or degeneration of `σ`: if `σ` belongs to `p i` and `θ'(θ(σ))` belongs to
`p j` for a morphism `i ⟶ j`, then `θ(σ)` belongs to both sets. -/
structure IsChainFamily (p : J → ∀ n, Set (Chain T n)) : Prop where
  face {i j : J} (f : i ⟶ j) {k m n : SimplexCategoryᵒᵖ} (θ : k ⟶ m) (θ' : m ⟶ n) (σ : Chain T k) :
    σ ∈ p i k → Chain.map θ' (Chain.map θ σ) ∈ p j n →
      Chain.map θ σ ∈ p i m ∧ Chain.map θ σ ∈ p j m
  trans {i j k : J} (f : i ⟶ j) (g : j ⟶ k) {n : SimplexCategoryᵒᵖ} (σ : Chain T n) :
    σ ∈ p i n → σ ∈ p k n → σ ∈ p j n

/-- The family of the intersections `s i ∩ t i` satisfies the conditions if the sets `s i` are
simplicial subsets which get larger, and the sets `t i` are complements of simplicial subsets which
get larger too. -/
theorem IsChainFamily.of_inter {s t : J → ∀ n, Set (Chain T n)}
    (hs : ∀ i {m n} (θ : m ⟶ n) (σ : Chain T m), σ ∈ s i m → Chain.map θ σ ∈ s i n)
    (ht : ∀ i {m n} (θ : m ⟶ n) (σ : Chain T m), Chain.map θ σ ∈ t i n → σ ∈ t i m)
    (hs' : ∀ {i j : J}, (i ⟶ j) → ∀ n, s i n ⊆ s j n)
    (ht' : ∀ {i j : J}, (i ⟶ j) → ∀ n, t j n ⊆ t i n) :
    IsChainFamily fun i n ↦ s i n ∩ t i n where
  face f _ _ _ θ θ' σ hσ h := by
    have h₁ := hs _ θ σ hσ.1
    have h₂ := ht _ θ' _ h.2
    exact ⟨⟨h₁, ht' f _ h₂⟩, hs' f _ h₁, h₂⟩
  trans f g _ σ h h' := ⟨hs' f _ h.1, ht' g _ h'.2⟩

variable (A) (p : J → ∀ n, Set (Chain T n)) (hp : IsChainFamily p)

/-- The simplicial abelian group of the chains on the simplices in `p i`. Faces which do not belong
to `p i` are omitted. -/
def chainComplex (i : J) : SSet.{u} where
  obj n := chains A (p i n)
  map {_ n} θ := TypeCat.ofHom fun c ↦ ⟨push (p i n) (Chain.map θ) c.1, push_mem _ _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext ?_
    exact push_id c.2
  map_comp {k m n} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext ?_
    exact (push_push (Chain.map θ) (Chain.map θ') c.1 fun σ hσ h ↦
      (hp.face (𝟙 i) θ θ' σ (mem_of_mem_support c.2 hσ) h).1).symm

/-- The simplicial abelian groups of the chains on the sets of simplices `p i`, as a functor in
`i`. Simplices which do not belong to the next set are omitted. -/
def chainDiagram : J ⥤ SSet.{u} where
  obj i := chainComplex A p hp i
  map {i j} f :=
    { app := fun n ↦ TypeCat.ofHom fun c ↦
        (⟨push (p j n) id c.1, push_mem _ _⟩ : chains A (p j n))
      naturality := fun m n θ ↦ by
        ext c
        refine Subtype.ext ?_
        exact (push_push (Chain.map θ) id c.1 fun σ hσ h ↦
          (hp.face f θ (𝟙 n) σ (mem_of_mem_support c.2 hσ) h).1).trans
            (push_push id (Chain.map θ) c.1 fun σ hσ h ↦
              (hp.face f (𝟙 m) θ σ (mem_of_mem_support c.2 hσ) h).2).symm }
  map_id i := by
    ext n c
    refine Subtype.ext ?_
    exact push_id c.2
  map_comp {i j k} f g := by
    ext n c
    refine Subtype.ext ?_
    exact (push_push id id c.1 fun σ hσ h ↦
      hp.trans f g σ (mem_of_mem_support c.2 hσ) h).symm

instance (i : J) (n : SimplexCategoryᵒᵖ) : AddCommGroup (((chainDiagram A p hp).obj i).obj n) :=
  inferInstanceAs (AddCommGroup (chains A (p i n)))

variable {A p hp}

theorem chainDiagram_map_add (i : J) {m n} (θ : m ⟶ n) (c d : ((chainDiagram A p hp).obj i).obj m) :
    ((chainDiagram A p hp).obj i).map θ (c + d) =
      ((chainDiagram A p hp).obj i).map θ c + ((chainDiagram A p hp).obj i).map θ d :=
  Subtype.ext (push_add _ _ _)

theorem kanComplex_chainDiagram (i : J) : ((chainDiagram A p hp).obj i).KanComplex :=
  kanComplex_of_map_add (chainDiagram_map_add i)

/-- If the simplices omitted by a map of the diagram are the only difference between the two sets,
then the map is surjective, and so it is a Kan fibration. -/
theorem fibration_chainDiagram_map {i j : J} (f : i ⟶ j) (h : ∀ n, p j n ⊆ p i n) :
    Fibration ((chainDiagram A p hp).map f) := by
  refine fibration_of_surjective_of_map_add (chainDiagram_map_add i) _
    (fun n c d ↦ Subtype.ext (push_add _ _ _)) fun n c ↦ ?_
  exact ⟨⟨c.1, fun σ h' ↦ c.2 σ fun hσ ↦ h' (h n hσ)⟩, Subtype.ext (push_id c.2)⟩

/-- **Mayer–Vietoris.** A commutative square for a union and an intersection of sets of simplices is
a pullback square. -/
theorem isPullback_chainDiagram {i j j' k : J} (f : i ⟶ j) (f' : i ⟶ j') (g : j ⟶ k) (g' : j' ⟶ k)
    (hc : f ≫ g = f' ≫ g') (h₁ : ∀ n, p i n = p j n ∪ p j' n) (h₂ : ∀ n, p k n = p j n ∩ p j' n) :
    IsPullback ((chainDiagram A p hp).map f) ((chainDiagram A p hp).map f')
      ((chainDiagram A p hp).map g) ((chainDiagram A p hp).map g') := by
  classical
  refine .of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, hc]
  · rintro c d ⟨h₃, h₄⟩
    refine Subtype.ext (Finsupp.ext fun σ ↦ ?_)
    by_cases hU : σ ∈ p j n
    · have h := DFunLike.congr_fun (congrArg Subtype.val h₃) σ
      exact (push_id_apply c.1 σ hU).symm.trans (h.trans (push_id_apply d.1 σ hU))
    by_cases hV : σ ∈ p j' n
    · have h := DFunLike.congr_fun (congrArg Subtype.val h₄) σ
      exact (push_id_apply c.1 σ hV).symm.trans (h.trans (push_id_apply d.1 σ hV))
    have h : σ ∉ p i n := fun h ↦ (h₁ n ▸ h : σ ∈ p j n ∪ p j' n).elim hU hV
    rw [c.2 σ h, d.2 σ h]
  · intro a b h
    have h' (σ) (hU : σ ∈ p j n) (hV : σ ∈ p j' n) : a.1 σ = b.1 σ :=
      have hk : σ ∈ p k n := (h₂ n).symm ▸ ⟨hU, hV⟩
      (push_id_apply a.1 σ hk).symm.trans
        ((DFunLike.congr_fun (congrArg Subtype.val h) σ).trans (push_id_apply b.1 σ hk))
    let c : Chain T n →₀ A := a.1 + b.1.filter (· ∉ p j n)
    have hcU (σ) (hU : σ ∈ p j n) : c σ = a.1 σ := by
      rw [Finsupp.add_apply, Finsupp.filter_apply_neg (· ∉ p j n) _ (not_not.2 hU), add_zero]
    have hcV (σ) (hV : σ ∈ p j' n) : c σ = b.1 σ := by
      by_cases hU : σ ∈ p j n
      · rw [hcU σ hU, h' σ hU hV]
      · rw [Finsupp.add_apply, Finsupp.filter_apply_pos (· ∉ p j n) _ hU, a.2 σ hU, zero_add]
    have hc : c ∈ chains A (p i n) := fun σ hσ ↦ by
      have hU : σ ∉ p j n := fun h ↦ hσ ((h₁ n).symm ▸ .inl h)
      have hV : σ ∉ p j' n := fun h ↦ hσ ((h₁ n).symm ▸ .inr h)
      rw [Finsupp.add_apply, Finsupp.filter_apply_pos (· ∉ p j n) _ hU, a.2 σ hU, b.2 σ hV,
        zero_add]
    refine ⟨⟨c, hc⟩, Subtype.ext (Finsupp.ext fun σ ↦ ?_), Subtype.ext (Finsupp.ext fun σ ↦ ?_)⟩
    · by_cases hU : σ ∈ p j n
      · exact (push_id_apply c σ hU).trans (hcU σ hU)
      · exact (push_mem _ _ σ hU).trans (a.2 σ hU).symm
    · by_cases hV : σ ∈ p j' n
      · exact (push_id_apply c σ hV).trans (hcV σ hV)
      · exact (push_mem _ _ σ hV).trans (b.2 σ hV).symm

/-- **Filtered unions of sets of simplices.** Let `c` be a cocone on a filtered diagram in `J` such
that the sets of simplices get larger along the diagram and the set for the cocone point is their
union. Then the chains on it are the colimit of the chains on the sets of the diagram. -/
theorem nonempty_isColimit_chainDiagram {I : Type u} [SmallCategory I] [CategoryTheory.IsFiltered I]
    {F : I ⥤ J} (c : Cocone F) (h : ∀ {a b : I}, (a ⟶ b) → ∀ n, p (F.obj a) n ⊆ p (F.obj b) n)
    (h' : ∀ n, p c.pt n = ⋃ a, p (F.obj a) n) :
    Nonempty (IsColimit ((chainDiagram A p hp).mapCocone c)) := by
  have hle (a : I) (n) : p (F.obj a) n ⊆ p c.pt n :=
    (h' n).symm ▸ Set.subset_iUnion (fun a ↦ p (F.obj a) n) a
  -- Omitting simplices does nothing along the diagram and to the cocone point.
  have hmono {q q' : ∀ n, Set (Chain T n)} (hq : ∀ n, q n ⊆ q' n) {n} (d : chains A (q n)) :
      d.1 ∈ chains A (q' n) := fun σ hσ ↦ d.2 σ fun h ↦ hσ (hq n h)
  refine ⟨evaluationJointlyReflectsColimits _ fun n ↦
    Types.FilteredColimit.isColimitOf _ _ (fun x ↦ ?_) fun a b x y hxy ↦ ?_⟩
  · -- The support of a chain is finite, so it is contained in one of the sets.
    obtain ⟨a, ha⟩ : ∃ a, ∀ σ ∈ x.1.support, σ ∈ p (F.obj a) n := by
      classical
      have key (s : Finset (Chain T n)) (hs : ∀ σ ∈ s, σ ∈ p c.pt n) :
          ∃ a, ∀ σ ∈ s, σ ∈ p (F.obj a) n := by
        induction s using Finset.induction_on with
        | empty =>
          exact ⟨Classical.choice CategoryTheory.IsFiltered.nonempty, fun σ hσ ↦ by simp at hσ⟩
        | insert σ s _ ih =>
          obtain ⟨a, ha⟩ := ih fun σ hσ ↦ hs σ (Finset.mem_insert_of_mem hσ)
          obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (h' n ▸ hs σ (Finset.mem_insert_self _ _))
          refine ⟨CategoryTheory.IsFiltered.max a b, fun τ hτ ↦ ?_⟩
          rcases Finset.mem_insert.1 hτ with rfl | hτ
          · exact h (CategoryTheory.IsFiltered.rightToMax a b) n hb
          · exact h (CategoryTheory.IsFiltered.leftToMax a b) n (ha τ hτ)
      exact key _ fun σ hσ ↦ mem_of_mem_support x.2 hσ
    refine ⟨a, ⟨x.1, fun σ hσ ↦ ?_⟩, Subtype.ext (push_id x.2).symm⟩
    by_contra h
    exact hσ (ha σ (Finsupp.mem_support_iff.2 h))
  · have hxy' : x.1 = y.1 :=
      (push_id (hmono (hle a) x)).symm.trans ((congrArg Subtype.val hxy).trans
        (push_id (hmono (hle b) y)))
    refine ⟨CategoryTheory.IsFiltered.max a b, CategoryTheory.IsFiltered.leftToMax a b,
      CategoryTheory.IsFiltered.rightToMax a b, Subtype.ext ?_⟩
    exact (push_id (hmono (h (CategoryTheory.IsFiltered.leftToMax a b)) x)).trans (hxy'.trans
      (push_id (hmono (h (CategoryTheory.IsFiltered.rightToMax a b)) y)).symm)

/-- Diagrams for equal families of sets of simplices are equal. -/
theorem chainDiagram_congr {p' : J → ∀ n, Set (Chain T n)} (h : p = p') :
    chainDiagram A p hp = chainDiagram A p' (h ▸ hp) := by
  subst h
  rfl

end SequenceChains

end

end HigherToposTheory
