module

public import HigherToposTheory.Chapter1.EndpointChain
public import HigherToposTheory.Chapter1.CoherentPosetHom
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Order.WithBot

/-!
# Strict-retraction obstruction and directed contractibility for HTT Example 1.1.5.9

In IAS HTT (April 9, 2017), Example 1.1.5.9 (printed p. 23 / PDF p. 41), the mapping
simplicial set `Map_{ℭ[N A]}(a, b)` is described as `N P_{a, b}` where `P_{a, b}` is the
inclusion poset of **all** linearly ordered subsets `S ⊆ A` with least element `a` and
greatest element `b`, with no finiteness qualifier. As established in
`HigherToposTheory.Chapter1.CoherentPosetHom` (`EndpointChain.homIso`), the actual
coherent realization hom `(endpoint a ⟶[SSet.{u}] endpoint b)` is canonically isomorphic
to `nerve (EndpointChain a b)`, the nerve of **finite** endpoint chains.

This leaf module formalizes the two-sided discrepancy recorded in Hub `#781`
(`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/781`),
without modifying `EndpointChain.lean`:

1. **Sharp strict-retraction obstruction**: the canonical simplicial inclusion
   `finiteToAllNerve a b : nerve (EndpointChain a b) ⟶ nerve (AllEndpointChain a b)`
   (and its transport `coherentHomToAllNerve a b` to `(endpoint a ⟶[SSet.{u}] endpoint b)`)
   admits a strict simplicial retraction if and only if every `C : AllEndpointChain a b`
   has finite underlying set (equivalently, `AllEndpointChain.ofFinite a b` is surjective,
   or `finiteToAllNerve a b` is an isomorphism).
2. **Sharp noncanonical simplicial-isomorphism obstruction**: there exists *any*
   simplicial isomorphism `nerve (EndpointChain a b) ≅ nerve (AllEndpointChain a b)`
   (or `(endpoint a ⟶[SSet.{u}] endpoint b) ≅ nerve (AllEndpointChain a b)`) if and only
   if every `C : AllEndpointChain a b` has finite underlying set.
3. **Explicit infinite-interval witness**: for endpoints `(0 : ℕ)` and `⊤` in `WithTop ℕ`,
   `natWithTopFullChain` is an infinite endpoint chain, so neither a strict simplicial
   retraction nor any simplicial isomorphism exists.
4. **Directed contractibility via explicit `Δ[1]` cylinders**: whenever `h : a ≤ b`,
   the two-point chain `{a, b}` is the literal least element of both `EndpointChain a b`
   and `AllEndpointChain a b`. Explicit `Δ[1]` cylinders (`finiteCylinder h`,
   `allCylinder h`, and `coherentHomCylinder h`) connect the round trips of the
   constant-back comparison `constEdgeFinite h` (and `constEdgeCoherentHom h`) to the
   identities, satisfying all four original endpoint cuts (`SSet.ι₀` and `SSet.ι₁`) and
   strict compatibility with `finiteToAllNerve a b` (and `coherentHomToAllNerve a b`).
   In particular, both nerves contract to `Δ[0]` via directed `Δ[1]` homotopies even
   when no strict retraction onto the finite core exists.

## Attribution

- `@Yonoha` (Keima Akasaka), Hub `#781` opening diagnosis
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/781`)
  and Lean-verified obstruction & directed-contractibility proof sketch in
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/781#issuecomment-7945818361`:
  adapted for `AllEndpointChain`, `nerveVertexOrderHom`, `exists_retraction_finiteToAllNerve_iff`,
  `exists_retraction_coherentHomToAllNerve_iff`, the `WithTop ℕ` strict-retraction
  counterexamples (`not_exists_retraction_finiteToAllNerve_withTopNat`,
  `not_exists_retraction_coherentHomToAllNerve_withTopNat`), `constEdgeFinite`,
  `finiteCylinder`, `allCylinder`, `coherentHomCylinder`, all four endpoint cuts, and
  compatibility with `finiteToAllNerve` / `coherentHomToAllNerve`.
- `@hora-algebra`, degree-one predecessor obstruction note in
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/781#issuecomment-7684716403`:
  adapted for the noncanonical simplicial-isomorphism obstruction
  (`finite_predecessors_endpointChain`, `infinite_predecessors_allEndpointChain`,
  `nonempty_iso_finiteAllNerve_iff`, `nonempty_iso_coherentHom_allNerve_iff`, and their
  `WithTop ℕ` corollaries).
- `@encosllo`, IAS HTT April 9, 2017 source confirmation in
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/781#issuecomment-7892024603`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Classical Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.EndpointChain

section AllEndpointChainPoset

variable {A : Type u} [PartialOrder A]

/-- The inclusion poset of all linearly ordered subsets of `A` with least element `a`
and greatest element `b` — the literal printed carrier `P_{a,b}` of HTT Example 1.1.5.9
(April 9, 2017, printed p. 23) without the finiteness restriction. -/
def AllEndpointChain (a b : A) : Type u :=
  {S : Set A // IsChain (· ≤ ·) S ∧ a ∈ S ∧ b ∈ S ∧ ∀ x ∈ S, a ≤ x ∧ x ≤ b}

namespace AllEndpointChain

variable {a b : A}

instance : PartialOrder (AllEndpointChain a b) :=
  inferInstanceAs (PartialOrder
    {S : Set A // IsChain (· ≤ ·) S ∧ a ∈ S ∧ b ∈ S ∧ ∀ x ∈ S, a ≤ x ∧ x ≤ b})

/-- The underlying subset of an unrestricted endpoint chain. -/
def toSet (C : AllEndpointChain a b) : Set A := C.val

theorem isChain (C : AllEndpointChain a b) : IsChain (· ≤ ·) C.toSet := C.property.1

theorem comparable (C : AllEndpointChain a b) {x y : A}
    (hx : x ∈ C.toSet) (hy : y ∈ C.toSet) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : x = y
  · exact Or.inl (le_of_eq hxy)
  · exact C.isChain hx hy hxy

theorem left (C : AllEndpointChain a b) : a ∈ C.toSet := C.property.2.1

theorem right (C : AllEndpointChain a b) : b ∈ C.toSet := C.property.2.2.1

theorem bounds (C : AllEndpointChain a b) {x : A} (hx : x ∈ C.toSet) : a ≤ x ∧ x ≤ b :=
  C.property.2.2.2 x hx

theorem le (C : AllEndpointChain a b) : a ≤ b := (C.bounds C.right).1

theorem le_iff (C D : AllEndpointChain a b) : C ≤ D ↔ C.toSet ⊆ D.toSet := Iff.rfl

@[ext]
theorem ext {C D : AllEndpointChain a b} (h : ∀ x, x ∈ C.toSet ↔ x ∈ D.toSet) : C = D :=
  Subtype.ext (Set.ext h)

/-- The two-point chain `{a, b}` inside `AllEndpointChain a b`. -/
def edge (h : a ≤ b) : AllEndpointChain a b := by
  refine ⟨{a, b}, ?_, by simp, by simp, ?_⟩
  · intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [h]
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [h]

@[simp]
theorem mem_edge (h : a ≤ b) (x : A) : x ∈ (edge h).toSet ↔ x = a ∨ x = b := by
  simp [edge, toSet]

/-- The two-point chain `{a, b}` is the literal least element of `AllEndpointChain a b`. -/
theorem edge_le (h : a ≤ b) (C : AllEndpointChain a b) : edge h ≤ C := by
  intro x hx
  rcases (mem_edge h x).mp hx with rfl | rfl
  · exact C.left
  · exact C.right

/-- Inclusion of finite endpoint chains into all endpoint chains as a monotone map. -/
def ofFinite (a b : A) : EndpointChain a b →o AllEndpointChain a b where
  toFun s :=
    ⟨(s.chain.finset : Set A),
      by
        intro x hx y hy _
        exact s.chain.comparable ⟨x, hx⟩ ⟨y, hy⟩,
      s.left, s.right,
      fun x hx ↦ s.bounds hx⟩
  monotone' _ _ h := Finset.coe_subset.mpr h

@[simp]
theorem mem_ofFinite (s : EndpointChain a b) (x : A) :
    x ∈ (ofFinite a b s).toSet ↔ x ∈ s.chain.finset := Iff.rfl

theorem ofFinite_le_iff {s t : EndpointChain a b} :
    ofFinite a b s ≤ ofFinite a b t ↔ s ≤ t :=
  Finset.coe_subset

theorem ofFinite_injective : Function.Injective (ofFinite a b) := by
  intro s t h
  ext x
  exact iff_of_eq (congrArg (fun C : AllEndpointChain a b ↦ x ∈ C.toSet) h)

@[simp]
theorem ofFinite_edge (h : a ≤ b) :
    ofFinite a b (EndpointChain.edge h) = edge h := by
  ext x
  simp

/-- Recover a finite endpoint chain from an unrestricted chain whose underlying set is finite. -/
noncomputable def toFinite (C : AllEndpointChain a b) (hC : C.toSet.Finite) :
    EndpointChain a b :=
  ⟨{ finset := hC.toFinset
     nonempty := ⟨a, hC.mem_toFinset.mpr C.left⟩
     comparable := fun x y ↦ C.comparable (hC.mem_toFinset.mp x.2) (hC.mem_toFinset.mp y.2) },
    hC.mem_toFinset.mpr C.left,
    hC.mem_toFinset.mpr C.right,
    fun _ hx ↦ C.bounds (hC.mem_toFinset.mp hx)⟩

@[simp]
theorem mem_toFinite (C : AllEndpointChain a b) (hC : C.toSet.Finite) (x : A) :
    x ∈ (toFinite C hC).chain.finset ↔ x ∈ C.toSet :=
  hC.mem_toFinset

@[simp]
theorem ofFinite_toFinite (C : AllEndpointChain a b) (hC : C.toSet.Finite) :
    ofFinite a b (toFinite C hC) = C := by
  ext x
  simp

@[simp]
theorem toFinite_ofFinite (s : EndpointChain a b) (hs : (ofFinite a b s).toSet.Finite) :
    toFinite (ofFinite a b s) hs = s := by
  ext x
  simp

theorem ofFinite_surjective_iff :
    Function.Surjective (ofFinite a b) ↔ ∀ C : AllEndpointChain a b, C.toSet.Finite := by
  constructor
  · intro hsurj C
    obtain ⟨s, rfl⟩ := hsurj C
    exact s.chain.finset.finite_toSet
  · intro hfin C
    exact ⟨toFinite C (hfin C), ofFinite_toFinite C (hfin C)⟩

end AllEndpointChain

/-- The two-point chain `{a, b}` is the literal least element of `EndpointChain a b`. -/
theorem edge_le {a b : A} (h : a ≤ b) (s : EndpointChain a b) : edge h ≤ s := by
  intro x hx
  rcases (mem_edge h x).mp hx with rfl | rfl
  · exact s.left
  · exact s.right

/-- The three-point finite chain `{a, x, b}` determined by an intermediate element
`a ≤ x ≤ b`. -/
noncomputable def tripleChain {a b x : A} (hax : a ≤ x) (hxb : x ≤ b) : EndpointChain a b :=
  (edge hax).comp (edge hxb)

@[simp]
theorem mem_tripleChain {a b x y : A} (hax : a ≤ x) (hxb : x ≤ b) :
    y ∈ (tripleChain hax hxb).chain.finset ↔ y = a ∨ y = x ∨ y = b := by
  simp only [tripleChain, mem_comp, mem_edge]
  tauto

theorem ofFinite_tripleChain_le {a b x : A} (C : AllEndpointChain a b) (hx : x ∈ C.toSet) :
    AllEndpointChain.ofFinite a b (tripleChain (C.bounds hx).1 (C.bounds hx).2) ≤ C := by
  rw [AllEndpointChain.le_iff]
  intro y hy
  rw [AllEndpointChain.mem_ofFinite, mem_tripleChain] at hy
  rcases hy with rfl | rfl | rfl
  · exact C.left
  · exact hx
  · exact C.right

end AllEndpointChainPoset

section NerveVertexOrderHom

variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- A simplicial map between nerves of partial orders induces a monotone map on vertices,
checked by transporting 1-simplices. -/
noncomputable def nerveVertexOrderHom (f : nerve P ⟶ nerve Q) : P →o Q where
  toFun p := nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm p))
  monotone' p q hpq := by
    let e : (nerve P) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE hpq)
    have h0 : (nerve P).map (SimplexCategory.δ (1 : Fin 2)).op e = nerveEquiv.symm p :=
      ComposableArrows.ext₀ rfl
    have h1 : (nerve P).map (SimplexCategory.δ (0 : Fin 2)).op e = nerveEquiv.symm q :=
      ComposableArrows.ext₀ rfl
    let e' : (nerve Q) _⦋1⦌ := f.app (op ⦋1⦌) e
    have he0 : e'.obj 0 = nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm p)) := by
      have nat := f.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op e
      rw [h0] at nat
      exact (congrArg (fun v : (nerve Q) _⦋0⦌ ↦ nerveEquiv v) nat).symm
    have he1 : e'.obj 1 = nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm q)) := by
      have nat := f.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op e
      rw [h1] at nat
      exact (congrArg (fun v : (nerve Q) _⦋0⦌ ↦ nerveEquiv v) nat).symm
    change nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm p)) ≤
      nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm q))
    rw [← he0, ← he1]
    exact (e'.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).le

@[simp]
theorem nerveVertexOrderHom_apply (f : nerve P ⟶ nerve Q) (p : P) :
    nerveVertexOrderHom f p = nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm p)) := rfl

@[simp]
theorem nerveVertexOrderHom_id :
    nerveVertexOrderHom (𝟙 (nerve P)) = OrderHom.id := by
  ext p
  exact nerveEquiv.apply_symm_apply p

@[simp]
theorem nerveVertexOrderHom_comp (f : nerve P ⟶ nerve Q) (g : nerve Q ⟶ nerve R) :
    nerveVertexOrderHom (f ≫ g) = (nerveVertexOrderHom g).comp (nerveVertexOrderHom f) := by
  ext p
  exact congrArg (fun v : (nerve Q) _⦋0⦌ ↦ nerveEquiv (g.app (op ⦋0⦌) v))
    (nerveEquiv.symm_apply_apply (f.app (op ⦋0⦌) (nerveEquiv.symm p))).symm

@[simp]
theorem nerveVertexOrderHom_nerveMap (φ : P →o Q) :
    nerveVertexOrderHom (nerveMap φ.monotone.functor) = φ := by
  ext p
  rfl

/-- An isomorphism between nerves of partial orders induces an order isomorphism on vertices. -/
noncomputable def nerveVertexOrderIso (e : nerve P ≅ nerve Q) : P ≃o Q := by
  have hleft : ∀ p : P, nerveVertexOrderHom e.inv (nerveVertexOrderHom e.hom p) = p := by
    intro p
    have h : nerveVertexOrderHom (e.hom ≫ e.inv) = OrderHom.id := by
      rw [e.hom_inv_id, nerveVertexOrderHom_id]
    rw [nerveVertexOrderHom_comp] at h
    exact congrArg (fun f : P →o P ↦ f p) h
  have hright : ∀ q : Q, nerveVertexOrderHom e.hom (nerveVertexOrderHom e.inv q) = q := by
    intro q
    have h : nerveVertexOrderHom (e.inv ≫ e.hom) = OrderHom.id := by
      rw [e.inv_hom_id, nerveVertexOrderHom_id]
    rw [nerveVertexOrderHom_comp] at h
    exact congrArg (fun f : Q →o Q ↦ f q) h
  exact
    { toFun := nerveVertexOrderHom e.hom
      invFun := nerveVertexOrderHom e.inv
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {p₁ p₂} ↦
        ⟨fun h ↦ by
          have h' : nerveVertexOrderHom e.inv (nerveVertexOrderHom e.hom p₁) ≤
              nerveVertexOrderHom e.inv (nerveVertexOrderHom e.hom p₂) :=
            (nerveVertexOrderHom e.inv).monotone h
          rwa [hleft p₁, hleft p₂] at h',
         fun h ↦ (nerveVertexOrderHom e.hom).monotone h⟩ }

end NerveVertexOrderHom

section RetractionAndIsoObstruction

noncomputable section

variable {A : Type u} [PartialOrder A]

/-- The canonical simplicial inclusion `N(EndpointChain a b) ⟶ N(AllEndpointChain a b)`
induced by `AllEndpointChain.ofFinite`. -/
def finiteToAllNerve (a b : A) :
    nerve (EndpointChain a b) ⟶ nerve (AllEndpointChain a b) :=
  nerveMap (AllEndpointChain.ofFinite a b).monotone.functor

instance finiteToAllNerve_mono (a b : A) : Mono (finiteToAllNerve a b) := by
  have : ∀ n : SimplexCategoryᵒᵖ, Mono ((finiteToAllNerve a b).app n) := fun n ↦
    (CategoryTheory.mono_iff_injective _).mpr fun σ τ h ↦ by
      apply nerve.ext_of_isThin
      funext i
      exact AllEndpointChain.ofFinite_injective
        (congrArg (fun ρ : (nerve (AllEndpointChain a b)).obj n ↦ ρ.obj i) h)
  exact NatTrans.mono_of_mono_app _

/-- The canonical simplicial inclusion from the actual coherent realization hom
`(endpoint a ⟶[SSet.{u}] endpoint b)` into the printed unrestricted-chain nerve
`nerve (AllEndpointChain a b)`. -/
def coherentHomToAllNerve (a b : A) :
    (endpoint a ⟶[SSet.{u}] endpoint b) ⟶ nerve (AllEndpointChain a b) :=
  (homIso a b).hom ≫ finiteToAllNerve a b

instance coherentHomToAllNerve_mono (a b : A) : Mono (coherentHomToAllNerve a b) :=
  mono_comp _ _

/-- **HTT Example 1.1.5.9, strict-retraction obstruction.** The simplicial inclusion
`finiteToAllNerve a b : N(EndpointChain a b) ⟶ N(AllEndpointChain a b)` admits a strict
simplicial retraction if and only if every unrestricted endpoint chain between `a` and `b`
is finite. -/
theorem exists_retraction_finiteToAllNerve_iff (a b : A) :
    (∃ r : nerve (AllEndpointChain a b) ⟶ nerve (EndpointChain a b),
        finiteToAllNerve a b ≫ r = 𝟙 (nerve (EndpointChain a b))) ↔
      ∀ C : AllEndpointChain a b, C.toSet.Finite := by
  constructor
  · rintro ⟨r, hr⟩ C
    let ρ : AllEndpointChain a b →o EndpointChain a b := nerveVertexOrderHom r
    have hfix : ∀ s : EndpointChain a b, ρ (AllEndpointChain.ofFinite a b s) = s := by
      intro s
      have hcomp := congrArg (fun f : EndpointChain a b →o EndpointChain a b ↦ f s)
        ((nerveVertexOrderHom_comp (finiteToAllNerve a b) r).symm.trans
          (by rw [hr, nerveVertexOrderHom_id]))
      simpa [ρ, finiteToAllNerve] using hcomp
    have hsub : C.toSet ⊆ ((ρ C).chain.finset : Set A) := by
      intro x hx
      let t := tripleChain (C.bounds hx).1 (C.bounds hx).2
      have hle : t ≤ ρ C := hfix t ▸ ρ.monotone (ofFinite_tripleChain_le C hx)
      have hxt : x ∈ t.chain.finset := by simp [t]
      exact hle hxt
    exact (ρ C).chain.finset.finite_toSet.subset hsub
  · intro hfin
    let g : AllEndpointChain a b →o EndpointChain a b :=
      { toFun := fun C ↦ AllEndpointChain.toFinite C (hfin C)
        monotone' := fun C D hCD ↦ (EndpointChain.le_iff _ _).mpr fun x hx ↦ by
          rw [AllEndpointChain.mem_toFinite] at hx ⊢
          exact hCD hx }
    refine ⟨nerveMap g.monotone.functor, ?_⟩
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro σ
    apply nerve.ext_of_isThin
    funext i
    exact AllEndpointChain.toFinite_ofFinite (σ.obj i) (hfin _)

/-- Equivalent characterization: `finiteToAllNerve a b` admits a strict simplicial
retraction if and only if `AllEndpointChain.ofFinite a b` is surjective. -/
theorem exists_retraction_finiteToAllNerve_iff_surjective (a b : A) :
    (∃ r : nerve (AllEndpointChain a b) ⟶ nerve (EndpointChain a b),
        finiteToAllNerve a b ≫ r = 𝟙 (nerve (EndpointChain a b))) ↔
      Function.Surjective (AllEndpointChain.ofFinite a b) :=
  (exists_retraction_finiteToAllNerve_iff a b).trans
    (AllEndpointChain.ofFinite_surjective_iff (a := a) (b := b)).symm

/-- Equivalent characterization: `finiteToAllNerve a b` admits a strict simplicial
retraction if and only if it is already a simplicial isomorphism. -/
theorem exists_retraction_finiteToAllNerve_iff_isIso (a b : A) :
    (∃ r : nerve (AllEndpointChain a b) ⟶ nerve (EndpointChain a b),
        finiteToAllNerve a b ≫ r = 𝟙 (nerve (EndpointChain a b))) ↔
      IsIso (finiteToAllNerve a b) := by
  constructor
  · intro h
    have hfin := (exists_retraction_finiteToAllNerve_iff a b).mp h
    let g : AllEndpointChain a b →o EndpointChain a b :=
      { toFun := fun C ↦ AllEndpointChain.toFinite C (hfin C)
        monotone' := fun C D hCD ↦ (EndpointChain.le_iff _ _).mpr fun x hx ↦ by
          rw [AllEndpointChain.mem_toFinite] at hx ⊢
          exact hCD hx }
    refine ⟨⟨nerveMap g.monotone.functor, ?_, ?_⟩⟩
    · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro σ
      apply nerve.ext_of_isThin; funext i
      exact AllEndpointChain.toFinite_ofFinite (σ.obj i) (hfin _)
    · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro σ
      apply nerve.ext_of_isThin; funext i
      exact AllEndpointChain.ofFinite_toFinite (σ.obj i) (hfin _)
  · intro _
    exact ⟨inv (finiteToAllNerve a b), IsIso.hom_inv_id _⟩

/-- **HTT Example 1.1.5.9, coherent-Hom strict-retraction obstruction.** The inclusion
`coherentHomToAllNerve a b : (endpoint a ⟶[SSet.{u}] endpoint b) ⟶ N(AllEndpointChain a b)`
admits a strict simplicial retraction if and only if every unrestricted endpoint chain
between `a` and `b` is finite. -/
theorem exists_retraction_coherentHomToAllNerve_iff (a b : A) :
    (∃ r : nerve (AllEndpointChain a b) ⟶ (endpoint a ⟶[SSet.{u}] endpoint b),
        coherentHomToAllNerve a b ≫ r = 𝟙 (endpoint a ⟶[SSet.{u}] endpoint b)) ↔
      ∀ C : AllEndpointChain a b, C.toSet.Finite := by
  rw [← exists_retraction_finiteToAllNerve_iff a b]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r ≫ (homIso a b).hom, ?_⟩
    have h1 : (homIso a b).inv ≫ (coherentHomToAllNerve a b ≫ r) ≫ (homIso a b).hom =
        (homIso a b).inv ≫ 𝟙 _ ≫ (homIso a b).hom := by rw [hr]
    simpa [coherentHomToAllNerve, Category.assoc] using h1
  · rintro ⟨r, hr⟩
    refine ⟨r ≫ (homIso a b).inv, ?_⟩
    simp [coherentHomToAllNerve, Category.assoc, reassoc_of% hr]

/-- Every finite endpoint chain has only finitely many predecessors in `EndpointChain a b`. -/
theorem finite_predecessors_endpointChain {a b : A} (s : EndpointChain a b) :
    {t : EndpointChain a b | t ≤ s}.Finite := by
  let φ : EndpointChain a b → (↥s.chain.finset → Bool) :=
    fun t x ↦ decide (x.1 ∈ t.chain.finset)
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) ?_
  intro t₁ ht₁ t₂ ht₂ h
  refine EndpointChain.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' := congrFun h ⟨x, ht₁ hx⟩
    simpa [φ, hx] using hx'
  · have hx' := congrFun h ⟨x, ht₂ hx⟩
    simpa [φ, hx] using hx'

/-- An infinite unrestricted endpoint chain has infinitely many predecessors in
`AllEndpointChain a b`, witnessed by the three-point subchains `{a, x, b}`. -/
theorem infinite_predecessors_allEndpointChain {a b : A} (C : AllEndpointChain a b)
    (hinf : C.toSet.Infinite) :
    {D : AllEndpointChain a b | D ≤ C}.Infinite := by
  have hdiff : (C.toSet \ ({a, b} : Set A)).Infinite :=
    hinf.sdiff (Set.toFinite ({a, b} : Set A))
  let f : {x : A // x ∈ C.toSet \ ({a, b} : Set A)} → AllEndpointChain a b :=
    fun x ↦ AllEndpointChain.ofFinite a b (tripleChain (C.bounds x.2.1).1 (C.bounds x.2.1).2)
  have hfinj : Function.Injective f := by
    rintro ⟨x, hxC, hxab⟩ ⟨y, hyC, hyab⟩ hxy
    have hxmem : x ∈ (f ⟨y, hyC, hyab⟩).toSet := by
      rw [← hxy]
      simp [f]
    simp only [f, AllEndpointChain.mem_ofFinite, mem_tripleChain] at hxmem
    have hne_a : x ≠ a := fun h ↦ hxab (by simp [h])
    have hne_b : x ≠ b := fun h ↦ hxab (by simp [h])
    rcases hxmem with h | rfl | h
    · exact (hne_a h).elim
    · rfl
    · exact (hne_b h).elim
  have : Infinite {x : A // x ∈ C.toSet \ ({a, b} : Set A)} := hdiff.to_subtype
  refine (Set.infinite_range_of_injective hfinj).mono ?_
  rintro _ ⟨⟨x, hxC, _⟩, rfl⟩
  exact ofFinite_tripleChain_le C hxC

/-- **HTT Example 1.1.5.9, noncanonical isomorphism obstruction.** There exists *any*
simplicial isomorphism `nerve (EndpointChain a b) ≅ nerve (AllEndpointChain a b)` if and
only if every unrestricted endpoint chain between `a` and `b` is finite. -/
theorem nonempty_iso_finiteAllNerve_iff (a b : A) :
    Nonempty (nerve (EndpointChain a b) ≅ nerve (AllEndpointChain a b)) ↔
      ∀ C : AllEndpointChain a b, C.toSet.Finite := by
  constructor
  · rintro ⟨e⟩ C
    by_contra hinf
    have hinf' : {D : AllEndpointChain a b | D ≤ C}.Infinite :=
      infinite_predecessors_allEndpointChain C hinf
    let φ : EndpointChain a b ≃o AllEndpointChain a b := nerveVertexOrderIso e
    have hfin : {D : AllEndpointChain a b | D ≤ C}.Finite := by
      refine Set.Finite.of_finite_image (f := φ.symm) ?_ φ.symm.injective.injOn
      refine (finite_predecessors_endpointChain (φ.symm C)).subset ?_
      rintro _ ⟨D, hDC, rfl⟩
      exact φ.symm.monotone hDC
    exact hinf' hfin
  · intro hfin
    have : IsIso (finiteToAllNerve a b) :=
      (exists_retraction_finiteToAllNerve_iff_isIso a b).mp
        ((exists_retraction_finiteToAllNerve_iff a b).mpr hfin)
    exact ⟨asIso (finiteToAllNerve a b)⟩

/-- **HTT Example 1.1.5.9, coherent-Hom noncanonical isomorphism obstruction.** The actual
coherent realization hom `(endpoint a ⟶[SSet.{u}] endpoint b)` is simplicially isomorphic
to `nerve (AllEndpointChain a b)` (even noncanonically) if and only if every unrestricted
endpoint chain between `a` and `b` is finite. -/
theorem nonempty_iso_coherentHom_allNerve_iff (a b : A) :
    Nonempty ((endpoint a ⟶[SSet.{u}] endpoint b) ≅ nerve (AllEndpointChain a b)) ↔
      ∀ C : AllEndpointChain a b, C.toSet.Finite := by
  rw [← nonempty_iso_finiteAllNerve_iff a b]
  exact ⟨fun ⟨e⟩ ↦ ⟨(homIso a b).symm.trans e⟩, fun ⟨e⟩ ↦ ⟨(homIso a b).trans e⟩⟩

end

end RetractionAndIsoObstruction

section WithTopNatCounterexample

noncomputable section

/-- The zero element of `WithTop ℕ`, serving as the lower endpoint in the Hub `#781`
counterexample. -/
abbrev withTopNatZero : WithTop ℕ := ((0 : ℕ) : WithTop ℕ)

/-- The full chain `WithTop ℕ` with endpoints `0` and `⊤`. -/
def natWithTopFullChain : AllEndpointChain withTopNatZero (⊤ : WithTop ℕ) where
  val := Set.univ
  property :=
    ⟨fun x _ y _ _ ↦ le_total x y,
     Set.mem_univ _, Set.mem_univ _,
     fun x _ ↦ ⟨by
       cases x with
       | top => exact le_top
       | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le n),
      le_top⟩⟩

/-- The full chain `[0, ⊤]` in `WithTop ℕ` is infinite. -/
theorem natWithTopFullChain_infinite : natWithTopFullChain.toSet.Infinite :=
  (Set.infinite_range_of_injective (WithTop.coe_injective (α := ℕ))).mono (Set.subset_univ _)

/-- For endpoints `0` and `⊤` in `WithTop ℕ`, the inclusion
`finiteToAllNerve : N(EndpointChain 0 ⊤) ⟶ N(AllEndpointChain 0 ⊤)` admits no strict
simplicial retraction. -/
theorem not_exists_retraction_finiteToAllNerve_withTopNat :
    ¬ ∃ r : nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ)) ⟶
        nerve (EndpointChain withTopNatZero (⊤ : WithTop ℕ)),
      finiteToAllNerve withTopNatZero (⊤ : WithTop ℕ) ≫ r = 𝟙 _ := by
  rw [exists_retraction_finiteToAllNerve_iff]
  intro h
  exact natWithTopFullChain_infinite (h natWithTopFullChain)

/-- For endpoints `0` and `⊤` in `WithTop ℕ`, the actual coherent realization hom inclusion
`(endpoint 0 ⟶[SSet.{0}] endpoint ⊤) ⟶ N(AllEndpointChain 0 ⊤)` admits no strict
simplicial retraction. -/
theorem not_exists_retraction_coherentHomToAllNerve_withTopNat :
    ¬ ∃ r : nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ)) ⟶
        (endpoint withTopNatZero ⟶[SSet.{0}] endpoint (⊤ : WithTop ℕ)),
      coherentHomToAllNerve withTopNatZero (⊤ : WithTop ℕ) ≫ r = 𝟙 _ := by
  rw [exists_retraction_coherentHomToAllNerve_iff]
  intro h
  exact natWithTopFullChain_infinite (h natWithTopFullChain)

/-- For endpoints `0` and `⊤` in `WithTop ℕ`, there is no simplicial isomorphism (even
noncanonical) between `N(EndpointChain 0 ⊤)` and `N(AllEndpointChain 0 ⊤)`. -/
theorem not_nonempty_iso_finiteAllNerve_withTopNat :
    ¬ Nonempty (nerve (EndpointChain withTopNatZero (⊤ : WithTop ℕ)) ≅
      nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ))) := by
  rw [nonempty_iso_finiteAllNerve_iff]
  intro h
  exact natWithTopFullChain_infinite (h natWithTopFullChain)

/-- For endpoints `0` and `⊤` in `WithTop ℕ`, there is no simplicial isomorphism (even
noncanonical) between the actual coherent realization hom
`(endpoint 0 ⟶[SSet.{0}] endpoint ⊤)` and the printed unrestricted-chain nerve
`N(AllEndpointChain 0 ⊤)`. -/
theorem not_nonempty_iso_coherentHom_allNerve_withTopNat :
    ¬ Nonempty ((endpoint withTopNatZero ⟶[SSet.{0}] endpoint (⊤ : WithTop ℕ)) ≅
      nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ))) := by
  rw [nonempty_iso_coherentHom_allNerve_iff]
  intro h
  exact natWithTopFullChain_infinite (h natWithTopFullChain)

end

end WithTopNatCounterexample

section DirectedContractibility

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Explicit `Δ[1]` directed contraction cylinder on the nerve of any partial order `P`
with a least element `bot`: at time `0` it collapses to `bot`, and at time `1` it is
the identity. -/
def nerveBottomCylinder (bot : P) (hbot : ∀ x : P, bot ≤ x) :
    nerve P ⊗ (Δ[1] : SSet.{u}) ⟶ nerve P where
  app n := ↾fun p ↦
    { obj := fun i ↦ if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then bot else p.1.obj i
      map := fun {i j} hij ↦ homOfLE <| by
        by_cases hi : (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0
        · simp [hi, hbot]
        · have hle : (SSet.stdSimplex.objEquiv p.2).toOrderHom i ≤
              (SSet.stdSimplex.objEquiv p.2).toOrderHom j :=
            (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone hij.le
          have hj : (SSet.stdSimplex.objEquiv p.2).toOrderHom j ≠ 0 := by
            intro hj0
            rw [hj0] at hle
            exact hi (le_antisymm hle (Fin.zero_le _))
          simp [hi, hj, (p.1.map hij).le] }
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext i
    rfl

/-- Cut of `nerveBottomCylinder` at vertex `0` (`SSet.ι₀`): the constant map at `bot`. -/
theorem nerveBottomCylinder_ι₀ (bot : P) (hbot : ∀ x : P, bot ≤ x) :
    SSet.ι₀ ≫ nerveBottomCylinder bot hbot = SSet.const (nerveEquiv.symm bot) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  apply nerve.ext_of_isThin
  funext i
  rfl

/-- Cut of `nerveBottomCylinder` at vertex `1` (`SSet.ι₁`): the identity on `nerve P`. -/
theorem nerveBottomCylinder_ι₁ (bot : P) (hbot : ∀ x : P, bot ≤ x) :
    SSet.ι₁ ≫ nerveBottomCylinder bot hbot = 𝟙 (nerve P) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  apply nerve.ext_of_isThin
  funext i
  have h1 : (SSet.stdSimplex.objEquiv (((SSet.ι₁ (X := nerve P)).app n σ).2)).toOrderHom i = 1 :=
    rfl
  have h1' : (SSet.stdSimplex.objEquiv (((SSet.ι₁ (X := nerve P)).app n σ).2)).toOrderHom i ≠ 0 := by
    rw [h1]
    decide
  change (if (SSet.stdSimplex.objEquiv (((SSet.ι₁ (X := nerve P)).app n σ).2)).toOrderHom i = 0
    then bot else (((SSet.ι₁ (X := nerve P)).app n σ).1).obj i) = σ.obj i
  split_ifs with h
  · exact (h1' h).elim
  · rfl

/-- Naturality of `nerveBottomCylinder` along any monotone map preserving the least element. -/
theorem nerveBottomCylinder_natural (φ : P →o Q)
    (botP : P) (hbotP : ∀ x : P, botP ≤ x)
    (botQ : Q) (hbotQ : ∀ y : Q, botQ ≤ y)
    (hφ : φ botP = botQ) :
    (nerveMap φ.monotone.functor ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ nerveBottomCylinder botQ hbotQ =
      nerveBottomCylinder botP hbotP ≫ nerveMap φ.monotone.functor := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply nerve.ext_of_isThin
  funext i
  change (if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then botQ else φ (p.1.obj i)) =
    φ (if (SSet.stdSimplex.objEquiv p.2).toOrderHom i = 0 then botP else p.1.obj i)
  split_ifs <;> simp [hφ]

variable {A : Type u} [PartialOrder A] {a b : A}

/-- The constant-back comparison map `N(AllEndpointChain a b) ⟶ N(EndpointChain a b)`
sending every chain to the literal minimum two-point chain `edge h = {a, b}`. -/
def constEdgeFinite (h : a ≤ b) :
    nerve (AllEndpointChain a b) ⟶ nerve (EndpointChain a b) :=
  SSet.const (nerveEquiv.symm (edge h))

/-- The constant-back comparison map landing in the actual coherent realization hom
`(endpoint a ⟶[SSet.{u}] endpoint b)`. -/
def constEdgeCoherentHom (h : a ≤ b) :
    nerve (AllEndpointChain a b) ⟶ (endpoint a ⟶[SSet.{u}] endpoint b) :=
  constEdgeFinite h ≫ (homIso a b).inv

theorem finiteToAllNerve_comp_constEdgeFinite (h : a ≤ b) :
    finiteToAllNerve a b ≫ constEdgeFinite h = SSet.const (nerveEquiv.symm (edge h)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

theorem constEdgeFinite_comp_finiteToAllNerve (h : a ≤ b) :
    constEdgeFinite h ≫ finiteToAllNerve a b =
      SSet.const (nerveEquiv.symm (AllEndpointChain.edge h)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  apply nerve.ext_of_isThin
  funext i
  exact AllEndpointChain.ofFinite_edge h

/-- Explicit `Δ[1]` directed contraction cylinder on `nerve (EndpointChain a b)` using the
literal minimum endpoint chain `edge h = {a, b}`. -/
def finiteCylinder (h : a ≤ b) :
    nerve (EndpointChain a b) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (EndpointChain a b) :=
  nerveBottomCylinder (edge h) (edge_le h)

/-- Explicit `Δ[1]` directed contraction cylinder on `nerve (AllEndpointChain a b)` using
the literal minimum endpoint chain `AllEndpointChain.edge h = {a, b}`. -/
def allCylinder (h : a ≤ b) :
    nerve (AllEndpointChain a b) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve (AllEndpointChain a b) :=
  nerveBottomCylinder (AllEndpointChain.edge h) (AllEndpointChain.edge_le h)

/-- Endpoint cut 1: restricting `finiteCylinder h` to `SSet.ι₀` recovers the round trip
`finiteToAllNerve a b ≫ constEdgeFinite h` (the constant map at `{a, b}`). -/
theorem finiteCylinder_ι₀ (h : a ≤ b) :
    SSet.ι₀ ≫ finiteCylinder h = finiteToAllNerve a b ≫ constEdgeFinite h := by
  rw [finiteCylinder, nerveBottomCylinder_ι₀, finiteToAllNerve_comp_constEdgeFinite]

/-- Endpoint cut 2: restricting `finiteCylinder h` to `SSet.ι₁` recovers the identity on
`nerve (EndpointChain a b)`. -/
theorem finiteCylinder_ι₁ (h : a ≤ b) :
    SSet.ι₁ ≫ finiteCylinder h = 𝟙 (nerve (EndpointChain a b)) :=
  nerveBottomCylinder_ι₁ (edge h) (edge_le h)

/-- Endpoint cut 3: restricting `allCylinder h` to `SSet.ι₀` recovers the round trip
`constEdgeFinite h ≫ finiteToAllNerve a b` (the constant map at `{a, b}`). -/
theorem allCylinder_ι₀ (h : a ≤ b) :
    SSet.ι₀ ≫ allCylinder h = constEdgeFinite h ≫ finiteToAllNerve a b := by
  rw [allCylinder, nerveBottomCylinder_ι₀, constEdgeFinite_comp_finiteToAllNerve]

/-- Endpoint cut 4: restricting `allCylinder h` to `SSet.ι₁` recovers the identity on
`nerve (AllEndpointChain a b)`. -/
theorem allCylinder_ι₁ (h : a ≤ b) :
    SSet.ι₁ ≫ allCylinder h = 𝟙 (nerve (AllEndpointChain a b)) :=
  nerveBottomCylinder_ι₁ (AllEndpointChain.edge h) (AllEndpointChain.edge_le h)

/-- Strict compatibility of the two `Δ[1]` contraction cylinders with the simplicial
inclusion `I = finiteToAllNerve a b`. -/
theorem finiteCylinder_comp_finiteToAllNerve (h : a ≤ b) :
    (finiteToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ allCylinder h =
      finiteCylinder h ≫ finiteToAllNerve a b :=
  nerveBottomCylinder_natural (AllEndpointChain.ofFinite a b)
    (edge h) (edge_le h)
    (AllEndpointChain.edge h) (AllEndpointChain.edge_le h)
    (AllEndpointChain.ofFinite_edge h)

/-- Explicit `Δ[1]` directed contraction cylinder transported across `homIso a b` to the
actual coherent realization hom `(endpoint a ⟶[SSet.{u}] endpoint b)`. -/
def coherentHomCylinder (h : a ≤ b) :
    (endpoint a ⟶[SSet.{u}] endpoint b) ⊗ (Δ[1] : SSet.{u}) ⟶
      (endpoint a ⟶[SSet.{u}] endpoint b) :=
  ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ finiteCylinder h ≫ (homIso a b).inv

/-- Endpoint cut of `coherentHomCylinder h` at `SSet.ι₀`: the round trip
`coherentHomToAllNerve a b ≫ constEdgeCoherentHom h`. -/
theorem coherentHomCylinder_ι₀ (h : a ≤ b) :
    SSet.ι₀ ≫ coherentHomCylinder h = coherentHomToAllNerve a b ≫ constEdgeCoherentHom h := by
  have hι : SSet.ι₀ ≫ ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) =
      (homIso a b).hom ≫ SSet.ι₀ := by
    simp [SSet.ι₀]
  calc
    SSet.ι₀ ≫ coherentHomCylinder h
        = (SSet.ι₀ ≫ ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))) ≫
            finiteCylinder h ≫ (homIso a b).inv := by
              simp [coherentHomCylinder, Category.assoc]
    _ = (homIso a b).hom ≫ (SSet.ι₀ ≫ finiteCylinder h) ≫ (homIso a b).inv := by
              rw [hι, Category.assoc, Category.assoc]
    _ = (homIso a b).hom ≫ (finiteToAllNerve a b ≫ constEdgeFinite h) ≫ (homIso a b).inv := by
              rw [finiteCylinder_ι₀]
    _ = coherentHomToAllNerve a b ≫ constEdgeCoherentHom h := by
              simp [coherentHomToAllNerve, constEdgeCoherentHom, Category.assoc]

/-- Endpoint cut of `coherentHomCylinder h` at `SSet.ι₁`: the identity on the actual
coherent realization hom. -/
theorem coherentHomCylinder_ι₁ (h : a ≤ b) :
    SSet.ι₁ ≫ coherentHomCylinder h = 𝟙 (endpoint a ⟶[SSet.{u}] endpoint b) := by
  have hι : SSet.ι₁ ≫ ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) =
      (homIso a b).hom ≫ SSet.ι₁ := by
    simp [SSet.ι₁]
  calc
    SSet.ι₁ ≫ coherentHomCylinder h
        = (SSet.ι₁ ≫ ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))) ≫
            finiteCylinder h ≫ (homIso a b).inv := by
              simp [coherentHomCylinder, Category.assoc]
    _ = (homIso a b).hom ≫ (SSet.ι₁ ≫ finiteCylinder h) ≫ (homIso a b).inv := by
              rw [hι, Category.assoc, Category.assoc]
    _ = (homIso a b).hom ≫ 𝟙 _ ≫ (homIso a b).inv := by
              rw [finiteCylinder_ι₁]
    _ = 𝟙 (endpoint a ⟶[SSet.{u}] endpoint b) := by
              simp

/-- The `SSet.ι₀` cut of `allCylinder h` also equals the coherent-Hom round trip
`constEdgeCoherentHom h ≫ coherentHomToAllNerve a b`. -/
theorem allCylinder_ι₀_coherentHom (h : a ≤ b) :
    SSet.ι₀ ≫ allCylinder h = constEdgeCoherentHom h ≫ coherentHomToAllNerve a b := by
  rw [allCylinder_ι₀]
  simp [constEdgeCoherentHom, coherentHomToAllNerve, Category.assoc]

/-- Strict compatibility of `coherentHomCylinder h` and `allCylinder h` with
`coherentHomToAllNerve a b`. -/
theorem coherentHomCylinder_comp_coherentHomToAllNerve (h : a ≤ b) :
    (coherentHomToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ allCylinder h =
      coherentHomCylinder h ≫ coherentHomToAllNerve a b := by
  have hten : (coherentHomToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) =
      ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        (finiteToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, coherentHomToAllNerve]
  calc
    (coherentHomToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ allCylinder h
        = ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
            (finiteToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ allCylinder h := by
              rw [hten, Category.assoc]
    _ = ((homIso a b).hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
            finiteCylinder h ≫ finiteToAllNerve a b := by
              rw [finiteCylinder_comp_finiteToAllNerve]
    _ = coherentHomCylinder h ≫ coherentHomToAllNerve a b := by
              simp [coherentHomCylinder, coherentHomToAllNerve, Category.assoc]

/-- Directed contractibility to `Δ[0]`: the unique map `nerve (EndpointChain a b) ⟶ Δ[0]`
and the inclusion of `edge h` have `fromPoint ≫ toPoint = 𝟙 Δ[0]`, and `finiteCylinder h`
connects `toPoint ≫ fromPoint` (at `SSet.ι₀`) to `𝟙` (at `SSet.ι₁`). -/
theorem finiteContractible_to_point (h : a ≤ b) :
    let toPt : nerve (EndpointChain a b) ⟶ (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    let fromPt : (Δ[0] : SSet.{u}) ⟶ nerve (EndpointChain a b) :=
      SSet.const (nerveEquiv.symm (edge h))
    fromPt ≫ toPt = 𝟙 (Δ[0] : SSet.{u}) ∧
      SSet.ι₀ ≫ finiteCylinder h = toPt ≫ fromPt ∧
      SSet.ι₁ ≫ finiteCylinder h = 𝟙 (nerve (EndpointChain a b)) := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_, finiteCylinder_ι₁ h⟩
  rw [finiteCylinder_ι₀, finiteToAllNerve_comp_constEdgeFinite]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

/-- Directed contractibility to `Δ[0]` for the printed unrestricted-chain nerve
`nerve (AllEndpointChain a b)`. -/
theorem allContractible_to_point (h : a ≤ b) :
    let toPt : nerve (AllEndpointChain a b) ⟶ (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    let fromPt : (Δ[0] : SSet.{u}) ⟶ nerve (AllEndpointChain a b) :=
      SSet.const (nerveEquiv.symm (AllEndpointChain.edge h))
    fromPt ≫ toPt = 𝟙 (Δ[0] : SSet.{u}) ∧
      SSet.ι₀ ≫ allCylinder h = toPt ≫ fromPt ∧
      SSet.ι₁ ≫ allCylinder h = 𝟙 (nerve (AllEndpointChain a b)) := by
  refine ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ?_, allCylinder_ι₁ h⟩
  rw [allCylinder_ι₀, constEdgeFinite_comp_finiteToAllNerve]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

end

end DirectedContractibility

end HigherToposTheory.EndpointChain
