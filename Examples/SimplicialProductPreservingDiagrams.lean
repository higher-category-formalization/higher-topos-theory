module

import HigherToposTheory.Chapter5.SimplicialProductPreservingDiagrams
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-!
# Examples and negative controls for HTT Lemma 5.5.9.9 on a non-discrete simplicial category

Exercises `HigherToposTheory/Chapter5/SimplicialProductPreservingDiagrams.lean` on a genuinely
non-discrete small simplicial category `D = EnrichedCat.of SSet.{0} ℕᵒᵖ` admitting covariant
finite products `Q : FiniteProducts D`:

1. **Non-discreteness witness**: `Hom_D (op 2) (op 1)` has a non-degenerate 1-simplex whose `δ₀`
   and `δ₁` faces are distinct.
2. **Positive witness for HTT Lemma 5.5.9.9 (1) & (2) with a provably non-Kan terminal value**:
   the free covariant diagram `thickFree = (free (op 2)).obj Δ[1]` is projectively cofibrant
   (`isCofibrant_covariantFree`), does NOT strictly preserve finite products, has value at the
   terminal object `op 0` isomorphic to `Δ[1]` which is provably NOT a Kan complex
   (`not_kanComplex_thickFree_terminal`), yet weakly preserves finite products; hence
   `covariant_unit_weakEquivalence` proves unconditionally that its reflection unit
   `thickFree ⟶ (G ∘ F)(thickFree)` is a weak equivalence (and a weak homotopy equivalence at
   every object `d : D`).
3. **Negative control 1 (projectively cofibrant diagram failing weak empty-product preservation)**:
   the free covariant diagram `boundaryFree = (free (op 2)).obj ∂Δ[1]` is projectively cofibrant,
   yet fails `CovariantWeaklyPreservesProducts Q` because its value at the terminal object `op 0`
   has two connected components (`∂Δ[1]`); its reflection unit is provably NOT a weak equivalence.
4. **Negative control 2 (empty-product preservation alone is insufficient)**:
   the diagram `badDiag` strictly preserves the empty product (`badDiag (op 0) = Δ[0]`), yet
   fails binary product preservation on `π₀`; consequently its reflection unit is provably NOT a
   weak equivalence.
5. **Ordinary-category compatibility**: `ordinary_lemma_5_5_9_9 PUnit.{1}` instantiates both
   clauses for the ordinary terminal category `PUnit`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits
open HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedProductReflection
open HigherToposTheory.SimplicialProductPreservingModel
open HigherToposTheory.SimplicialProductPreservingDiagrams
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.Examples.SimplicialProductPreservingDiagrams

/-! ### Non-discrete small simplicial category `D` with covariant finite products -/

/-- The simplicial set whose `n`-simplices are `(n + 1)`-tuples of elements of `A`. -/
private def vertices (A : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → A
  map f := ↾fun v i ↦ v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

local instance : EnrichedCategory SSet.{0} ℕ where
  Hom x y := vertices (Fin x → Fin y)
  id _ := { app _ := ↾fun _ _ ↦ id, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p i ↦ p.2 i ∘ p.1 i, naturality _ _ _ := rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

/-- The underlying presheaf-side simplicial category `C = ℕ`. -/
private abbrev C : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} ℕ

/-- Our covariant simplicial category `D = Cᵒᵖ` admitting finite products. -/
private abbrev D : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} ℕᵒᵖ

private def indices (X : Family C) : Fin (Fintype.card (Σ i, Fin (X.obj i))) ≃
    (Σ i, Fin (X.obj i)) := (Fintype.equivFin _).symm

private def P : Products C where
  obj X := Fintype.card (Σ i, Fin (X.obj i))
  ι X i := { app _ := ↾fun _ _ j ↦ (indices X).symm ⟨i, j⟩, naturality _ _ _ := rfl }
  bijective X d n := by
    constructor
    · intro f g h
      funext v j
      let p := indices X j
      have e := congrFun (congrFun (congrFun h p.1) v) p.2
      change f v ((indices X).symm (indices X j)) = g v ((indices X).symm (indices X j)) at e
      simpa only [Equiv.symm_apply_apply] using e
    · intro f
      refine ⟨fun v j ↦ f ((indices X) j).1 v ((indices X) j).2, ?_⟩
      funext i v j
      have e := (indices X).apply_symm_apply ⟨i, j⟩
      exact congrArg (fun p : Σ i, Fin (X.obj i) ↦ f p.1 v p.2) e

/-- Covariant finite products on `D = ℕᵒᵖ` (given by disjoint union cardinalities in `ℕ`). -/
private def Q : FiniteProducts D where
  obj X := op (P.obj ⟨X.size, fun i ↦ (X.obj i).unop⟩)
  π X i := P.ι ⟨X.size, fun j ↦ (X.obj j).unop⟩ i
  bijective X d n := P.bijective ⟨X.size, fun j ↦ (X.obj j).unop⟩ d.unop n

private abbrev d0 : D := op (0 : ℕ)
private abbrev d1 : D := op (1 : ℕ)
private abbrev d2 : D := op (2 : ℕ)

private abbrev emptyFamD : Family D := ⟨0, Fin.elim0⟩
private abbrev pairFamD : Family D := ⟨2, fun _ ↦ d1⟩

/-! ### Witness 1: Non-discreteness of `D` -/

/-- `D` is genuinely non-discrete: `Hom_D (op 2) (op 1)` has a 1-simplex with distinct `0`- and
`1`-faces. -/
example :
    ∃ e : (d2 ⟶[SSet.{0}] d1).obj (op ⦋1⦌),
      (d2 ⟶[SSet.{0}] d1).map (SimplexCategory.δ (0 : Fin 2)).op e ≠
        (d2 ⟶[SSet.{0}] d1).map (SimplexCategory.δ (1 : Fin 2)).op e := by
  refine ⟨fun t _ ↦ t, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  exact (by decide : (1 : Fin 2) ≠ 0) h0

/-! ### Helper: any simplicial set isomorphic to `Δ[1]` is NOT a Kan complex -/

/-- No simplicial set isomorphic to `Δ[1]` is a Kan complex: the horn `Λ[2, 0] ⟶ Δ[1]` with
vertices `0 ↦ 0, 1 ↦ 1, 2 ↦ 0` (`d₂ = (0 ≤ 1)` and `d₁ = (0 ≤ 0)`) admits no filler in `Δ[1]`,
since a filler would require `d₀ = (1 ≤ 0)`. -/
private theorem not_kanComplex_of_iso_delta1 {X : SSet.{0}} (e : (Δ[1] : SSet.{0}) ≅ X) :
    ¬ X.KanComplex := by
  intro hKan
  let f : (Λ[2, 0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
    { app := fun ⟨d⟩ ↦ d.rec fun n ↦ TypeCat.ofHom fun s ↦
        stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk
            ⟨fun i ↦ if stdSimplex.asOrderHom s.1 i = 1 then 1 else 0,
             fun i j hij ↦ by
               have hle : stdSimplex.asOrderHom s.1 i ≤ stdSimplex.asOrderHom s.1 j :=
                 (stdSimplex.asOrderHom s.1).monotone hij
               have hNotBoth : ¬ (∃ a, stdSimplex.asOrderHom s.1 a = 1) ∨
                   ¬ (∃ b, stdSimplex.asOrderHom s.1 b = 2) := by
                 by_contra hBoth
                 push Not at hBoth
                 obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hBoth
                 have hMem := (SSet.mem_horn_iff _ _).1 s.2
                 apply hMem
                 apply Set.eq_univ_iff_forall.2
                 intro k
                 fin_cases k
                 · exact Or.inr rfl
                 · exact Or.inl ⟨a, ha⟩
                 · exact Or.inl ⟨b, hb⟩
               by_cases hi : stdSimplex.asOrderHom s.1 i = 1
               · by_cases hj : stdSimplex.asOrderHom s.1 j = 1
                 · simp [hi, hj]
                 · have h1le : (1 : Fin 3) ≤ stdSimplex.asOrderHom s.1 j := hi ▸ hle
                   have h2 : stdSimplex.asOrderHom s.1 j = 2 := by
                     generalize stdSimplex.asOrderHom s.1 j = y at hj h1le
                     fin_cases y <;> simp_all
                   rcases hNotBoth with h1 | h2'
                   · exact absurd ⟨i, hi⟩ h1
                   · exact absurd ⟨j, h2⟩ h2'
               · change (if stdSimplex.asOrderHom s.1 i = 1 then (1 : Fin 2) else 0) ≤ _
                 simp only [hi, ↓reduceIte]
                 exact Fin.zero_le _⟩)
      naturality := by
        rintro ⟨d₁⟩ ⟨d₂⟩ g
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext
        intro s
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        rfl }
  obtain ⟨fillX, hfillX⟩ := SSet.KanComplex.hornFilling (n := 1) (i := 0) (f ≫ e.hom)
  let fill : (Δ[2] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := fillX ≫ e.inv
  have hfill : (horn 2 0).ι ≫ fill = f := by
    dsimp only [fill]
    rw [← Category.assoc, ← hfillX, Category.assoc, e.hom_inv_id, Category.comp_id]
  let m : ⦋2⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv fill)
  have hFace (j : Fin 3) (hj : j ≠ 0) :
      SimplexCategory.δ j ≫ m =
        stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (horn.face 0 j hj) ≫ f)) := by
    have h1 : SSet.yonedaEquiv.symm (horn.face (n := 1) 0 j hj) ≫ (horn 2 0).ι =
        stdSimplex.δ j := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have h2 : stdSimplex.δ j ≫ fill = SSet.yonedaEquiv.symm (horn.face (n := 1) 0 j hj) ≫ f := by
      rw [← h1, Category.assoc, hfill]
    have h3 := congrArg (fun g ↦ stdSimplex.objEquiv (SSet.yonedaEquiv g)) h2
    rw [stdSimplex.yonedaEquiv_δ_comp] at h3
    exact h3
  have hm1 : m.toOrderHom 1 = 1 :=
    congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ ↦ g.toOrderHom 1) (hFace 2 (by decide))
  have hm2 : m.toOrderHom 2 = 0 :=
    congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ ↦ g.toOrderHom 1) (hFace 1 (by decide))
  have hle : m.toOrderHom 1 ≤ m.toOrderHom 2 :=
    m.toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)
  rw [hm1, hm2] at hle
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle

/-! ### Witness 2: HTT Lemma 5.5.9.9 (1) & (2) with non-Kan terminal value `Δ[1]` -/

/-- The free covariant diagram at `d2 = op 2` generated by `Δ[0]` (i.e., `Hom_D(d2, -)`). -/
private abbrev reprD2 : CovariantDiagram D :=
  (SimplicialPresheafDiagram.free (B := EnrichedCat.of SSet.{0} Dᵒᵖ) (op d2)).obj Δ[0]

/-- The free covariant diagram at `d2 = op 2` generated by `Δ[1]` (`Hom_D(d2, -) × Δ[1]`). -/
private abbrev thickFree : CovariantDiagram D :=
  (SimplicialPresheafDiagram.free (B := EnrichedCat.of SSet.{0} Dᵒᵖ) (op d2)).obj Δ[1]

private theorem reprD2_preserves : CovariantPreservesProducts Q reprD2 := by
  rw [covariantPreservesProducts_iff]
  intro X n
  change Function.Bijective
    (fun v : ((op (Q.obj X) ⟶[SSet.{0}] op d2).obj n) × ((Δ[0] : SSet.{0}).obj n) ↦
      fun i : Fin X.size ↦
        (comp (C := EnrichedCat.of SSet.{0} Dᵒᵖ) ((Q.π X i).app n PUnit.unit) v.1, v.2))
  have hBij := Q.toOppositeProducts.bijective ⟨X.size, fun i ↦ op (X.obj i)⟩ (op d2) n
  let pt0 : (Δ[0] : SSet.{0}).obj n := stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)
  have hSub : ∀ a b : (Δ[0] : SSet.{0}).obj n, a = b := fun a b ↦ by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext _
    exact Subsingleton.elim (α := Fin 1) _ _
  constructor
  · intro a b hab
    apply Prod.ext
    · exact hBij.1 (funext fun i ↦ congrArg Prod.fst (congrFun hab i))
    · exact hSub a.2 b.2
  · intro f
    obtain ⟨h, hh⟩ := hBij.2 (fun i ↦ (f i).1)
    refine ⟨(h, pt0), funext fun i ↦ Prod.ext (congrFun hh i) (hSub _ _)⟩

private def collapseFree : thickFree ⟶ reprD2 :=
  (SimplicialPresheafDiagram.free (B := EnrichedCat.of SSet.{0} Dᵒᵖ) (op d2)).map
    (stdSimplex.isTerminalObj₀.from Δ[1])

private theorem collapseFree_weakEquivalence :
    SimplicialPresheafDiagram.projectiveWeakEquivalences (EnrichedCat.of SSet.{0} Dᵒᵖ) collapseFree := by
  intro c
  unfold collapseFree
  rw [SimplicialPresheafDiagram.free_map_component]
  have hΔ : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      (isWeaklyContractible_stdSimplex _) (isWeaklyContractible_stdSimplex _)
  exact simplicialGeometricWeakEquivalences_tensor (𝟙 _) _
    (simplicialGeometricWeakEquivalences.id_mem _) hΔ

private theorem thickFree_weaklyPreserves : CovariantWeaklyPreservesProducts Q thickFree :=
  (covariantWeaklyPreservesProducts_iff_of_weakEquivalence Q collapseFree
    collapseFree_weakEquivalence).2 (covariantWeaklyPreservesProducts_of_preserves Q reprD2 reprD2_preserves)

/-- `thickFree` does NOT strictly preserve finite products (its value at the empty product
`op (Q.obj emptyFamD)` has two distinct vertices from `Δ[1]`). -/
theorem not_covariantPreservesProducts_thickFree : ¬ CovariantPreservesProducts Q thickFree := by
  rw [covariantPreservesProducts_iff]
  intro hp
  have hbij := hp emptyFamD (op ⦋0⦌)
  let h0 : (op (Q.obj emptyFamD) ⟶[SSet.{0}] op d2).obj (op ⦋0⦌) :=
    fun _ j ↦ Fin.elim0 ((indices ⟨0, Fin.elim0⟩ j).1)
  let a (i : Fin 2) : (thickFree.presheaf.value (op (Q.obj emptyFamD))).obj (op ⦋0⦌) :=
    (h0, stdSimplex.obj₀Equiv.symm i)
  have heq : a 0 = a 1 := hbij.1 (funext fun i ↦ Fin.elim0 i)
  have hi := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd heq)
  exact (by decide : (0 : Fin 2) ≠ 1) hi

/-- The value of `thickFree` at the terminal object `Q.obj emptyFamD` is isomorphic to `Δ[1]`
and is therefore provably NOT a Kan complex. -/
theorem not_kanComplex_thickFree_terminal :
    ¬ (thickFree.presheaf.value (op (Q.obj emptyFamD))).KanComplex := by
  have hSub : ∀ n (a b : (op (Q.obj emptyFamD) ⟶[SSet.{0}] op d2).obj n), a = b := by
    intro n a b
    funext v j
    exact Fin.elim0 ((indices ⟨0, Fin.elim0⟩ j).1)
  let h0 (n : SimplexCategoryᵒᵖ) : (op (Q.obj emptyFamD) ⟶[SSet.{0}] op d2).obj n :=
    fun _ j ↦ Fin.elim0 ((indices ⟨0, Fin.elim0⟩ j).1)
  let e : (Δ[1] : SSet.{0}) ≅ thickFree.presheaf.value (op (Q.obj emptyFamD)) :=
    { hom := { app := fun n ↦ TypeCat.ofHom fun x ↦ (h0 n, x), naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun n ↦ TypeCat.ofHom fun p ↦ p.2, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
        exact Prod.ext (hSub n _ _) rfl }
  exact not_kanComplex_of_iso_delta1 e

/-- **Positive witness for HTT Lemma 5.5.9.9 (1) & (2)** on the non-discrete simplicial category
`D`: (1) `covariantReflectionAdjunction Q` is a Quillen adjunction, and (2) for the projectively
cofibrant, weakly-not-strictly product-preserving diagram `thickFree` (whose terminal value is
provably NOT a Kan complex), the reflection unit `thickFree ⟶ (G ∘ F)(thickFree)` is a weak
equivalence (and a weak homotopy equivalence at every `d : D`). -/
example :
    (letI := covariantProjectiveModelCategory D
     letI := covariantStrictModelCategory Q
     IsQuillenAdjunction (covariantReflectionAdjunction Q)) ∧
    (letI := covariantProjectiveModelCategory D
     IsCofibrant thickFree ∧
       WeakEquivalence ((covariantReflectionAdjunction Q).unit.app thickFree)) ∧
    (∀ d : D, simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component
        ((covariantReflectionAdjunction Q).unit.app thickFree) (op d))) := by
  let := covariantProjectiveModelCategory D
  have hCof : IsCofibrant thickFree := isCofibrant_covariantFree (D := D) d2 Δ[1]
  exact ⟨covariant_reflection_isQuillenAdjunction Q,
    ⟨hCof, covariant_unit_weakEquivalence Q thickFree thickFree_weaklyPreserves⟩,
    fun d ↦ covariant_unit_weakEquivalence_component Q thickFree thickFree_weaklyPreserves hCof d⟩

/-! ### Negative Control 1: Projectively cofibrant diagram failing weak empty-product preservation -/

/-- The free covariant diagram at `d2 = op 2` generated by `∂Δ[1]` (two discrete points). -/
private abbrev boundaryFree : CovariantDiagram D :=
  (SimplicialPresheafDiagram.free (B := EnrichedCat.of SSet.{0} Dᵒᵖ) (op d2)).obj (∂Δ[1] : SSet.{0})

/-- `boundaryFree` is projectively cofibrant, yet fails weak preservation of the empty product
(`∂Δ[1]` has two connected components); consequently its reflection unit is NOT a weak
equivalence (showing `WeaklyPreservesProducts` cannot be dropped in HTT Lemma 5.5.9.9(2)). -/
theorem not_weakEquivalence_unit_boundaryFree :
    letI := covariantProjectiveModelCategory D
    IsCofibrant boundaryFree ∧
      ¬ CovariantWeaklyPreservesProducts Q boundaryFree ∧
      ¬ WeakEquivalence ((covariantReflectionAdjunction Q).unit.app boundaryFree) := by
  let := covariantProjectiveModelCategory D
  have hCof : IsCofibrant boundaryFree := isCofibrant_covariantFree (D := D) d2 (∂Δ[1] : SSet.{0})
  have hNotWeak : ¬ CovariantWeaklyPreservesProducts Q boundaryFree := by
    intro hw
    have hBij : Function.Bijective
        (mapπ₀ (Diagram.productComparison Q.toOppositeProducts boundaryFree
          ⟨0, Fin.elim0⟩)) :=
      (isIso_iff_bijective _).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _ (hw ⟨0, Fin.elim0⟩))
    let h0 : (op (Q.obj emptyFamD) ⟶[SSet.{0}] op d2).obj (op ⦋0⦌) :=
      fun _ j ↦ Fin.elim0 ((indices ⟨0, Fin.elim0⟩ j).1)
    let bPt (i : Fin 2) : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm i, by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨i.rev, fun ⟨a, ha⟩ ↦ ?_⟩
        fin_cases a
        fin_cases i <;> exact absurd ha (by decide)⟩
    let v (i : Fin 2) : (boundaryFree.presheaf.value (op (Q.obj emptyFamD))).obj (op ⦋0⦌) :=
      (h0, bPt i)
    have hSubEmpty : ∀ a b :
        π₀ (tuple (fun i : Fin 0 ↦ boundaryFree.presheaf.value (Fin.elim0 i))), a = b := by
      intro a b
      obtain ⟨x, rfl⟩ := π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := π₀.mk_surjective b
      exact congrArg π₀.mk (funext fun i ↦ Fin.elim0 i)
    have hEqπ0 : π₀.mk (v 0) = π₀.mk (v 1) :=
      hBij.1 (hSubEmpty _ _)
    let tag : π₀ (boundaryFree.presheaf.value (op (Q.obj emptyFamD))) → Fin 2 :=
      π₀.lift (fun p ↦ stdSimplex.obj₀Equiv p.2.1) (fun x y e ↦ by
        have hConst : ∀ s : (∂Δ[1] : SSet.{0}) _⦋1⦌,
            stdSimplex.obj₀Equiv ((∂Δ[1] : SSet.{0}).δ 1 s).1 =
              stdSimplex.obj₀Equiv ((∂Δ[1] : SSet.{0}).δ 0 s).1 := by
          intro s
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
          have h0ne : (stdSimplex.objEquiv s.1).toOrderHom 0 ≠ j := fun h ↦ hj ⟨0, h⟩
          have h1ne : (stdSimplex.objEquiv s.1).toOrderHom 1 ≠ j := fun h ↦ hj ⟨1, h⟩
          have hEq01 : (stdSimplex.objEquiv s.1).toOrderHom 0 =
              (stdSimplex.objEquiv s.1).toOrderHom 1 := by
            generalize (stdSimplex.objEquiv s.1).toOrderHom 0 = a at h0ne
            generalize (stdSimplex.objEquiv s.1).toOrderHom 1 = b at h1ne
            fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
          exact hEq01
        have hSrc := congrArg (fun p ↦ stdSimplex.obj₀Equiv p.2.1) e.src_eq
        have hTgt := congrArg (fun p ↦ stdSimplex.obj₀Equiv p.2.1) e.tgt_eq
        exact hSrc.symm.trans ((hConst e.edge.2).trans hTgt))
    have h01 : (0 : Fin 2) = 1 := congrArg tag hEqπ0
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  refine ⟨hCof, hNotWeak, fun hWE ↦ hNotWeak ?_⟩
  have hReflWeak : CovariantWeaklyPreservesProducts Q
      ((covariantInclusion Q).obj ((covariantReflection Q).obj boundaryFree)) :=
    covariantWeaklyPreservesProducts_of_preserves Q _
      ((covariantReflection Q).obj boundaryFree).property
  exact (covariantWeaklyPreservesProducts_iff_of_weakEquivalence Q
    ((covariantReflectionAdjunction Q).unit.app boundaryFree)
    ((covariant_weakEquivalence_iff _).1 hWE)).2 hReflWeak

/-! ### Negative Control 2: Empty-product preservation alone does not suffice -/

private def badValue (n : ℕ) : SSet.{0} :=
  Nat.casesOn n Δ[0] (fun _ ↦ (SimplicialObject.const (Type 0)).obj (Fin 2))

private def badAction (x y : ℕ) :
    ((show C from x) ⟶[SSet.{0}] (show C from y)) ⊗ badValue y ⟶ badValue x :=
  Nat.casesOn (motive := fun x ↦ ((show C from x) ⟶[SSet.{0}] (show C from y)) ⊗ badValue y ⟶ badValue x) x
    (stdSimplex.isTerminalObj₀.from _)
    (fun _ ↦ Nat.casesOn (motive := fun y ↦
        ((show C from (_ + 1)) ⟶[SSet.{0}] (show C from y)) ⊗ badValue y ⟶
          (SimplicialObject.const (Type 0)).obj (Fin 2)) y
      { app _ := ↾fun p ↦ Fin.elim0 (p.1 0 0)
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext
          intro p
          exact Fin.elim0 (p.1 0 0) }
      (fun _ ↦ snd _ _))

/-- A covariant simplicial diagram on `D` that strictly preserves the empty product
(`badDiag (op 0) = Δ[0]`) yet fails binary product preservation on `π₀`. -/
private def badDiag : CovariantDiagram D :=
  ⟨SimplicialPresheaf.ofAction (fun x : EnrichedCat.of SSet.{0} Dᵒᵖ ↦ badValue x.unop.unop)
    (fun x y : EnrichedCat.of SSet.{0} Dᵒᵖ ↦ badAction x.unop.unop y.unop.unop)
    (fun x ↦ by
      rcases x with ⟨⟨x⟩⟩
      cases x with
      | zero => exact stdSimplex.isTerminalObj₀.hom_ext _ _
      | succ _ =>
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro v; rfl)
    (fun x y z ↦ by
      rcases x with ⟨⟨x⟩⟩
      rcases y with ⟨⟨y⟩⟩
      rcases z with ⟨⟨z⟩⟩
      cases x with
      | zero => exact stdSimplex.isTerminalObj₀.hom_ext _ _
      | succ _ =>
        cases y with
        | zero =>
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro p
          exact Fin.elim0 (p.1 0 0)
        | succ _ =>
          cases z with
          | zero =>
            apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro p
            exact Fin.elim0 (p.2.1 0 0)
          | succ _ =>
            apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨_, _, v⟩; rfl)⟩

/-- `badDiag` strictly preserves the empty product, yet fails binary product preservation on `π₀`,
so its reflection unit is NOT a weak equivalence. -/
theorem not_weakEquivalence_unit_badDiag :
    letI := covariantProjectiveModelCategory D
    IsIso (Diagram.productComparison Q.toOppositeProducts badDiag ⟨0, Fin.elim0⟩) ∧
      ¬ CovariantWeaklyPreservesProducts Q badDiag ∧
      ¬ WeakEquivalence ((covariantReflectionAdjunction Q).unit.app badDiag) := by
  let := covariantProjectiveModelCategory D
  have hEmptyIso : IsIso (Diagram.productComparison Q.toOppositeProducts badDiag ⟨0, Fin.elim0⟩) := by
    let emptyTuple : SSet.{0} :=
      tuple (fun i : Fin 0 ↦ badDiag.presheaf.value (Fin.elim0 i))
    have ht : IsTerminal emptyTuple :=
      IsTerminal.ofUniqueHom (fun S : SSet.{0} ↦ tupleLift fun i : Fin 0 ↦ Fin.elim0 i)
        (fun S f ↦ (tupleIsLimit _).hom_ext fun ⟨i⟩ ↦ Fin.elim0 i)
    have hP0 : (Q.obj emptyFamD).unop = 0 := by
      change Fintype.card (Σ i : Fin 0, Fin (Fin.elim0 i)) = 0
      exact Fintype.card_eq_zero
    have hval : IsTerminal (badDiag.presheaf.value (op (Q.obj emptyFamD))) := by
      change IsTerminal (badValue (Q.obj emptyFamD).unop)
      rw [hP0]
      exact stdSimplex.isTerminalObj₀
    have hcomp : Diagram.productComparison Q.toOppositeProducts badDiag ⟨0, Fin.elim0⟩ =
        (hval.uniqueUpToIso ht).hom := ht.hom_ext _ _
    rw [hcomp]
    infer_instance
  have hNotWeak : ¬ CovariantWeaklyPreservesProducts Q badDiag := by
    intro hw
    have hc : Function.Bijective
        (mapπ₀ (Diagram.productComparison Q.toOppositeProducts badDiag ⟨2, fun _ ↦ op d1⟩)) :=
      (isIso_iff_bijective _).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _ (hw ⟨2, fun _ ↦ op d1⟩))
    let T : SSet.{0} := tuple (fun _ : Fin 2 ↦ (SimplicialObject.const (Type 0)).obj (Fin 2))
    let target : T _⦋0⦌ := fun i : Fin 2 ↦ i
    obtain ⟨u, hu⟩ := hc.2 (π₀.mk (X := T) target)
    obtain ⟨v, rfl⟩ := π₀.mk_surjective u
    let check : π₀ T → Prop :=
      π₀.lift (X := T) (fun f ↦ f 0 = f 1) (fun x y e ↦ by
        have hxy : x = y := e.src_eq.symm.trans e.tgt_eq
        rw [hxy])
    have heq : check (mapπ₀ (Diagram.productComparison Q.toOppositeProducts badDiag
        ⟨2, fun _ ↦ op d1⟩) (π₀.mk v)) = check (π₀.mk (X := T) target) := congrArg check hu
    have hP2 : (Q.obj pairFamD).unop = 2 := by
      change Fintype.card (Σ _ : Fin 2, Fin 1) = 2
      simp
    have hact_aux : ∀ (y : ℕ) (_ : y = 2) (w : (badValue y).obj (op ⦋0⦌))
        (a b : ((show C from (1 : ℕ)) ⟶[SSet.{0}] (show C from y)).obj (op ⦋0⦌)),
        (badAction 1 y).app (op ⦋0⦌) ⟨a, w⟩ = (badAction 1 y).app (op ⦋0⦌) ⟨b, w⟩ := by
      rintro _ rfl _ _ _
      rfl
    have hdiag : ((Diagram.productComparison Q.toOppositeProducts badDiag
        ⟨2, fun _ ↦ op d1⟩).app (op ⦋0⦌) v) 0 =
        ((Diagram.productComparison Q.toOppositeProducts badDiag
        ⟨2, fun _ ↦ op d1⟩).app (op ⦋0⦌) v) 1 := by
      change (badDiag.presheaf.action (op d1) (op (Q.obj pairFamD))).app (op ⦋0⦌)
          ⟨Q.toOppositeProducts.leg ⟨2, fun _ ↦ op d1⟩ 0 (op ⦋0⦌), v⟩ =
        (badDiag.presheaf.action (op d1) (op (Q.obj pairFamD))).app (op ⦋0⦌)
          ⟨Q.toOppositeProducts.leg ⟨2, fun _ ↦ op d1⟩ 1 (op ⦋0⦌), v⟩
      have hbad : badDiag.presheaf.action (op d1) (op (Q.obj pairFamD)) =
          badAction 1 (Q.obj pairFamD).unop := by
        unfold badDiag
        rw [SimplicialPresheaf.ofAction_action]
      rw [hbad]
      exact hact_aux (Q.obj pairFamD).unop hP2 v _ _
    have h01 : (0 : Fin 2) = 1 := Eq.mp heq hdiag
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  refine ⟨hEmptyIso, hNotWeak, fun hWE ↦ hNotWeak ?_⟩
  have hReflWeak : CovariantWeaklyPreservesProducts Q
      ((covariantInclusion Q).obj ((covariantReflection Q).obj badDiag)) :=
    covariantWeaklyPreservesProducts_of_preserves Q _
      ((covariantReflection Q).obj badDiag).property
  exact (covariantWeaklyPreservesProducts_iff_of_weakEquivalence Q
    ((covariantReflectionAdjunction Q).unit.app badDiag)
    ((covariant_weakEquivalence_iff _).1 hWE)).2 hReflWeak

/-! ### Witness 5: Ordinary-category specialization (matching Proposition 5.5.9.2) -/

/-- Ordinary-category form of HTT Lemma 5.5.9.9 on `PUnit`. -/
example :
    (letI := ProductPreservingDiagramModel.modelCategory (C := PUnit.{1})
     letI := projectiveKanQuillenModelCategory PUnit.{1}
     IsQuillenAdjunction (ProductPreservingDiagramModel.reflectionAdjunction (C := PUnit.{1}))) ∧
    (letI := projectiveKanQuillenModelCategory PUnit.{1}
     ∀ (F : PUnit.{1} ⥤ SSet.{0}), ProductPreservingDiagramModel.WeaklyPreservesFiniteProducts F →
       [IsCofibrant F] →
       WeakEquivalence ((ProductPreservingDiagramModel.reflectionAdjunction (C := PUnit.{1})).unit.app F)) :=
  ordinary_lemma_5_5_9_9 PUnit.{1}

end HigherToposTheory.Examples.SimplicialProductPreservingDiagrams
