module

public import HigherToposTheory.Chapter2.RelativeHomotopyStrictFiber
public import LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn

/-!
# Relative homotopy over a base and the fiber of the Leibniz cotensor

[HTT §2.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=119) (April 9, 2017, printed
p. 101), in the paragraph before Definition 2.3.3.1, gives two descriptions of the relation
"`f` and `f'` are homotopic relative to `A` over `S`" for an inner fibration `p : X ⟶ S`, a map
`i : A ⟶ B` and two fillers `f, f' : B ⟶ X` of a square `u : A ⟶ X`, `v : B ⟶ S`. The source
draws `i` as an ordinary arrow, with no monomorphism hypothesis; Definition 2.3.3.1 only uses
the boundary inclusions `∂Δⁿ ⊆ Δⁿ`. The two descriptions are:

1. `f` and `f'` are equivalent as objects of the fiber of `X^B ⟶ X^A ×_{S^A} S^B`;
2. there is a cylinder `B × Δ¹ ⟶ X` from `f` to `f'` lying over `p ∘ f ∘ π_B`, constant along
   `A`, whose edge at each vertex `b` is an equivalence in the fiber `X_{p(f(b))}`.

The Book definition `IsHomotopicRelOver` is the second description. This module proves that
the two agree for every inner fibration `p` and every base `S`, in two steps:

* for a simplicial monomorphism `i : A ⟶ B` (`isHomotopicRelOver_iff_relativeFiber_iso`). All
  the homotopy theory is in this case, and its statement assumes `[Mono i]`;
* for an arbitrary map `i : A ⟶ B` (`isHomotopicRelOver_iff_relativeFiber_iso_of_hom`), by
  reduction to the inclusion of the image of `i`.

Here "the fiber" is the strict pullback `relativeFiber i p u v h` of the Leibniz cotensor along
the point `(u, v)`, and "equivalent as objects" means isomorphic in its homotopy category. The
terminal base is `RelativeHomotopyStrictFiber.isHomotopicRelOver_iff_fixedRestriction_iso`.

## Main declarations

* `leibnizCotensor i p : X^B ⟶ X^A ×_{S^A} S^B`, equal to Mathlib's Leibniz pullback
  (`leibnizCotensor_eq`), and `relativeFiber i p u v h`, its strict fiber over the point
  `squarePoint i p u v h` given by the square `u ≫ p = i ≫ v`. The fiber is a quasicategory
  (`relativeFiber_quasicategory`), and maps into it are the families lying over `v` and
  restricting to `u` (`relativeFamilyEquiv`).
* `isIso_homMk_iff_isFiberEquivalence`: an edge of the fiber is an equivalence exactly when
  its track at each vertex `b` of `B` is an equivalence in the fiber of `p` over `v(b)`.
  This statement assumes that `i` is a monomorphism.
* `isHomotopicRelOver_iff_relativeFiber_iso`: the comparison of the two descriptions for a
  monomorphism `i`.
* `IsHomotopicRelOver.symm_of_innerFibration`, `IsHomotopicRelOver.trans_of_innerFibration`
  and `isHomotopicRelOver_equivalence`: the relation is an equivalence relation on fillers,
  for all monomorphisms and not only boundary inclusions.
* `relativeFiberEpiIso`, `isHomotopicRelOver_epi_comp_iff`: for an epimorphism `e : A ⟶ I`
  and any `m : I ⟶ B`, the strict relative fibers of `m` and of `e ≫ m` are isomorphic, and
  the two relative homotopy relations agree.
* `relativeFiber_quasicategory_of_hom`, `isHomotopicRelOver_iff_relativeFiber_iso_of_hom`,
  `IsHomotopicRelOver.symm_of_innerFibration_of_hom`,
  `IsHomotopicRelOver.trans_of_innerFibration_of_hom` and
  `isHomotopicRelOver_equivalence_of_hom`: the same results for an arbitrary map `i`.

## Proof

Only the implication from fiberwise equivalences to an equivalence of the fiber needs work.
As in the pointwise criterion for internal Homs (Riehl–Verity, *Elements of ∞-Category
Theory*, Corollary 1.1.22), a left inverse is produced by filling a first outer two-horn, and
the left inverse again has fiberwise invertible tracks. The filling problem
(`exists_vertical_firstOuterTwoHorn_extension`) asks to extend a map on
`Λ[2, 0] ⊗ B ∪ Δ[2] ⊗ A` to `Δ[2] ⊗ B` over a base map that is constant in the horn direction.
It is solved cell by cell along `i` (`exists_extension_of_cells`). Over a cell `Δ[n] ⟶ B` the
problem is pulled back to the simplex, where the total space is a quasicategory in which the
relevant edge is invertible, and the shared first outer horn prism lemma applies.

The base map of the filling problem is constant in the horn direction. This is what makes the
reduction to a simplex possible: over a base that is not a quasicategory, an equivalence of a
fiber need not be `p`-coCartesian, so the same horn over an arbitrary simplex of `S` need not
fill. An informal example, not formalized here: in the quotient of `Δ²` that collapses the
edge `{0, 1}`, the inclusion of the edge `{0, 2}` is an inner fibration `Δ¹ ⟶ Δ² / Δ^{0,1}`,
and the degenerate edge at its source is not coCartesian.

## Arbitrary maps

For an arbitrary `i : A ⟶ B`, factor `i` through its image as `A ↠ I ↪ B`. Since the functor
`- ⊗ K` preserves epimorphisms, a family `B ⊗ K ⟶ X` restricts to the constant family at `u`
along `A` if and only if it restricts to the constant family at the induced map `w : I ⟶ X`
along `I` (`restriction_iff_of_epi`). So the strict relative fibers for `i` and for `I ↪ B`
represent the same families and are isomorphic (`relativeFiberEpiIso`), the cylinder
descriptions agree (`isHomotopicRelOver_epi_comp_iff`), and the comparison follows from the
monomorphism case. The reduction was suggested in review on Hub #4944.

## Attribution

`exists_extension_of_cells` and its attaching step generalize
`exists_firstOuterTwoHorn_extension_of_mono_surjective_vertices` and
`exists_firstOuterTwoHorn_extension_of_attach_family` of `lean-formalizations`
(`LeanFormalizations/Quasicategories/FirstOuterHornRelativeSkeleton.lean` and
`FirstOuterHornSkeletalStage.lean`, MIT OR Apache-2.0) from a quasicategory target to a map
over a base with a cellwise hypothesis, and the left inverse construction follows
`LeanFormalizations/Quasicategories/PointwiseIsomorphisms.lean`. The adapted proofs use the
Mathlib relative cell complex of a monomorphism by Joël Riou.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyFiber

noncomputable section

/-! ### Cellwise extension along a monomorphism -/

section Cellwise

open SSet.relativeCellComplexOfMono

private def tensorLeftSigmaCocone {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} (maps : (i : I) → D ⊗ U i ⟶ X) :
    Cocone (Discrete.functor U ⋙ tensorLeft D) where
  pt := X
  ι := Discrete.natTrans fun i ↦ maps i.as

private def tensorLeftSigmaDesc {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} (maps : (i : I) → D ⊗ U i ⟶ X) :
    D ⊗ ∐ U ⟶ X :=
  (isColimitOfPreserves (tensorLeft D) (colimit.isColimit (Discrete.functor U))).desc
    (tensorLeftSigmaCocone D U maps)

private theorem tensorLeftSigmaDesc_ι {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} (maps : (i : I) → D ⊗ U i ⟶ X) (i : I) :
    (D ◁ Sigma.ι U i) ≫ tensorLeftSigmaDesc D U maps = maps i :=
  (isColimitOfPreserves (tensorLeft D) (colimit.isColimit (Discrete.functor U))).fac
    (tensorLeftSigmaCocone D U maps) ⟨i⟩

private theorem tensorLeftSigma_hom_ext {I : Type u} (D : SSet.{u}) (U : I → SSet.{u})
    {X : SSet.{u}} {f g : D ⊗ ∐ U ⟶ X}
    (h : ∀ i, (D ◁ Sigma.ι U i) ≫ f = (D ◁ Sigma.ι U i) ≫ g) : f = g := by
  apply (isColimitOfPreserves (tensorLeft D) (colimit.isColimit (Discrete.functor U))).hom_ext
  rintro ⟨i⟩
  exact h i

private theorem exists_extension_of_attach_family {I : Type u} {H T K P X Y : SSet.{u}}
    (j : H ⟶ T) (q : X ⟶ Y) {n : ℕ}
    (b : (∐ fun _ : I ↦ (boundary n : SSet.{u})) ⟶ K) (r : K ⟶ P)
    (k : (∐ fun _ : I ↦ (Δ[n] : SSet.{u})) ⟶ P)
    (push : IsPushout b (Limits.Sigma.map fun _ : I ↦ (boundary n).ι) r k)
    (f : H ⊗ P ⟶ X) (old : T ⊗ K ⟶ X) (base : T ⊗ P ⟶ Y)
    (hOld : (j ▷ K) ≫ old = (H ◁ r) ≫ f)
    (hold : old ≫ q = (T ◁ r) ≫ base)
    (hCell : ∀ x : I, ∃ d : T ⊗ Δ[n] ⟶ X,
      (T ◁ (boundary n).ι) ≫ d =
        (T ◁ (Sigma.ι (fun _ : I ↦ (boundary n : SSet.{u})) x ≫ b)) ≫ old ∧
      (j ▷ (Δ[n] : SSet.{u})) ≫ d =
        (H ◁ (Sigma.ι (fun _ : I ↦ (Δ[n] : SSet.{u})) x ≫ k)) ≫ f ∧
      d ≫ q = (T ◁ (Sigma.ι (fun _ : I ↦ (Δ[n] : SSet.{u})) x ≫ k)) ≫ base) :
    ∃ g : T ⊗ P ⟶ X, (T ◁ r) ≫ g = old ∧ (j ▷ P) ≫ g = f ∧ g ≫ q = base := by
  let B := boundary.{u} n
  let U : I → SSet.{u} := fun _ ↦ B
  let V : I → SSet.{u} := fun _ ↦ Δ[n]
  let d (x : I) := (hCell x).choose
  let side := tensorLeftSigmaDesc T V d
  have compatible : (T ◁ Limits.Sigma.map (fun _ : I ↦ B.ι)) ≫ side = (T ◁ b) ≫ old := by
    apply tensorLeftSigma_hom_ext T U
    intro x
    rw [← whiskerLeft_comp_assoc, Limits.Sigma.ι_map, whiskerLeft_comp_assoc,
      tensorLeftSigmaDesc_ι, (hCell x).choose_spec.1, ← whiskerLeft_comp_assoc]
  let square := (tensorLeft T).map_isPushout push
  let g := square.desc old side compatible.symm
  have hj : (T ◁ r) ≫ g = old := square.inl_desc _ _ _
  have hk : (T ◁ k) ≫ g = side := square.inr_desc _ _ _
  refine ⟨g, hj, ?_, ?_⟩
  · apply ((tensorLeft H).map_isPushout push).hom_ext
    · change (H ◁ r) ≫ (j ▷ P) ≫ g = (H ◁ r) ≫ f
      rw [whisker_exchange_assoc, hj]
      exact hOld
    · change (H ◁ k) ≫ (j ▷ P) ≫ g = (H ◁ k) ≫ f
      rw [whisker_exchange_assoc, hk]
      apply tensorLeftSigma_hom_ext H V
      intro x
      rw [whisker_exchange_assoc, tensorLeftSigmaDesc_ι, (hCell x).choose_spec.2.1,
        ← whiskerLeft_comp_assoc]
  · apply square.hom_ext
    · change (T ◁ r) ≫ g ≫ q = (T ◁ r) ≫ base
      rw [← Category.assoc, hj, hold]
    · change (T ◁ k) ≫ g ≫ q = (T ◁ k) ≫ base
      rw [← Category.assoc, hk]
      apply tensorLeftSigma_hom_ext T V
      intro x
      rw [← Category.assoc, tensorLeftSigmaDesc_ι, (hCell x).choose_spec.2.2,
        ← whiskerLeft_comp_assoc]

/-- Extension along a monomorphism `i : K ⟶ P`, one cell at a time. A map on
`T ⊗ K ∪ H ⊗ P` over a map `base : T ⊗ P ⟶ Y` extends to `T ⊗ P` over `base` as soon as
the corresponding extension problem can be solved over every cell of `i`, for an arbitrary
value on the boundary of the cell. No uniform lifting property is assumed, so the hypothesis
may depend on the cell. -/
theorem exists_extension_of_cells {H T K P X Y : SSet.{u}} (j : H ⟶ T) (q : X ⟶ Y)
    (i : K ⟶ P) [Mono i]
    (f : H ⊗ P ⟶ X) (old : T ⊗ K ⟶ X) (base : T ⊗ P ⟶ Y)
    (hOld : (j ▷ K) ≫ old = (H ◁ i) ≫ f) (hold : old ≫ q = (T ◁ i) ≫ base)
    (hCell : ∀ (n : ℕ) (c : Cell i n) (d₀ : T ⊗ (boundary n : SSet.{u}) ⟶ X),
      (j ▷ (boundary n : SSet.{u})) ≫ d₀ = (H ◁ ((boundary n).ι ≫ c.map)) ≫ f →
      d₀ ≫ q = (T ◁ ((boundary n).ι ≫ c.map)) ≫ base →
      ∃ d : T ⊗ Δ[n] ⟶ X, (T ◁ (boundary n).ι) ≫ d = d₀ ∧
        (j ▷ (Δ[n] : SSet.{u})) ≫ d = (H ◁ c.map) ≫ f ∧ d ≫ q = (T ◁ c.map) ≫ base) :
    ∃ g : T ⊗ P ⟶ X, (T ◁ i) ≫ g = old ∧ (j ▷ P) ≫ g = f ∧ g ≫ q = base := by
  let rcc := SSet.relativeCellComplexOfMono i
  let S (n : ℕ) := (skeletonOfMono i n : SSet.{u})
  let inc (n : ℕ) : S n ⟶ P := (skeletonOfMono i n).ι
  let F (n : ℕ) : H ⊗ S n ⟶ X := (H ◁ inc n) ≫ f
  let Step (n : ℕ) := { next : T ⊗ S n ⟶ X //
    (j ▷ S n) ≫ next = F n ∧ next ≫ q = (T ◁ inc n) ≫ base }
  let isoBot : S 0 ≅ K :=
    Subcomplex.eqToIso (skeletonOfMono_zero i) ≪≫ (asIso (Subcomplex.toRange i)).symm
  have hIso : isoBot.inv ≫ inc 0 = i := by
    dsimp [isoBot, inc]
    simp
  have hIso' : isoBot.hom ≫ i = inc 0 := by
    calc
      isoBot.hom ≫ i = isoBot.hom ≫ isoBot.inv ≫ inc 0 :=
        congrArg (isoBot.hom ≫ ·) hIso.symm
      _ = inc 0 := by rw [Iso.hom_inv_id_assoc]
  let start : Step 0 := ⟨(T ◁ isoBot.hom) ≫ old, by
    dsimp only [F]
    rw [← whisker_exchange_assoc, hOld, ← whiskerLeft_comp_assoc, hIso'], by
    rw [Category.assoc, hold, ← whiskerLeft_comp_assoc, hIso']⟩
  have fstep (n : ℕ) : (H ◁ r i n) ≫ F (n + 1) = F n := by
    dsimp only [F]
    rw [← whiskerLeft_comp_assoc]
    rfl
  have bstep (n : ℕ) : (T ◁ r i n) ≫ (T ◁ inc (n + 1)) ≫ base = (T ◁ inc n) ≫ base := by
    rw [← whiskerLeft_comp_assoc]
    rfl
  have advance (n : ℕ) (prev : Step n) : ∃ next : Step (n + 1),
      (T ◁ r i n) ≫ next.val = prev.val := by
    have cells (c : Cell i n) : ∃ d : T ⊗ Δ[n] ⟶ X,
        (T ◁ (boundary n).ι) ≫ d =
          (T ◁ (Sigma.ι (fun _ : Cell i n ↦ (boundary n : SSet.{u})) c ≫ t i n)) ≫ prev.val ∧
        (j ▷ (Δ[n] : SSet.{u})) ≫ d =
          (H ◁ (Sigma.ι (fun _ : Cell i n ↦ (Δ[n] : SSet.{u})) c ≫ b i n)) ≫ F (n + 1) ∧
        d ≫ q = (T ◁ (Sigma.ι (fun _ : Cell i n ↦ (Δ[n] : SSet.{u})) c ≫ b i n)) ≫
          (T ◁ inc (n + 1)) ≫ base := by
      have ht : (Sigma.ι (fun _ : Cell i n ↦ (boundary n : SSet.{u})) c ≫ t i n) ≫ inc n =
          (boundary n).ι ≫ c.map := by
        simp [inc]
      have hb : (Sigma.ι (fun _ : Cell i n ↦ (Δ[n] : SSet.{u})) c ≫ b i n) ≫ inc (n + 1) =
          c.map := c.ι_b_ι
      obtain ⟨d, h₁, h₂, h₃⟩ := hCell n c
        ((T ◁ (Sigma.ι (fun _ : Cell i n ↦ (boundary n : SSet.{u})) c ≫ t i n)) ≫ prev.val)
        (by
          rw [← whisker_exchange_assoc, prev.property.1]
          dsimp only [F]
          rw [← whiskerLeft_comp_assoc, ht])
        (by rw [Category.assoc, prev.property.2, ← whiskerLeft_comp_assoc, ht])
      refine ⟨d, h₁, ?_, ?_⟩
      · dsimp only [F]
        rw [h₂, ← whiskerLeft_comp_assoc, hb]
      · rw [h₃, ← whiskerLeft_comp_assoc, hb]
    obtain ⟨next, hprev, hnext, hbase⟩ := exists_extension_of_attach_family j q
      (t i n) (r i n) (b i n) (isPushout i n) (F (n + 1)) prev.val ((T ◁ inc (n + 1)) ≫ base)
      (prev.property.1.trans (fstep n).symm) (prev.property.2.trans (bstep n).symm) cells
    exact ⟨⟨next, hnext, hbase⟩, hprev⟩
  let build : (d : ℕ) → Step d :=
    Nat.rec start (fun d prev ↦ (advance d prev).choose)
  have hNext (d : ℕ) : (T ◁ r i d) ≫ (build (d + 1)).val = (build d).val :=
    (advance d (build d)).choose_spec
  have hLe {m n : ℕ} (le : m ≤ n) :
      (T ◁ Subcomplex.homOfLE ((skeletonOfMono i).monotone le)) ≫ (build n).val =
        (build m).val := by
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp le
      change (T ◁ 𝟙 _) ≫ (build 0).val = (build 0).val
      simp
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le le with rfl | hlt
      · change (T ◁ 𝟙 _) ≫ (build (n + 1)).val = (build (n + 1)).val
        simp
      · have hle := Nat.lt_succ_iff.mp hlt
        have eq : Subcomplex.homOfLE ((skeletonOfMono i).monotone le) =
            Subcomplex.homOfLE ((skeletonOfMono i).monotone hle) ≫ r i n := rfl
        rw [eq, whiskerLeft_comp_assoc, hNext n, ih hle]
  let cocone : Cocone (rcc.F ⋙ tensorLeft T) :=
    { pt := X
      ι :=
        { app := fun d => (build d).val
          naturality := fun m n h => by
            change (T ◁ Subcomplex.homOfLE ((skeletonOfMono i).monotone (leOfHom h))) ≫
              (build n).val = (build m).val ≫ 𝟙 X
            rw [Category.comp_id]
            exact hLe (leOfHom h) } }
  let timeLimit := isColimitOfPreserves (tensorLeft T) rcc.isColimit
  let g := timeLimit.desc cocone
  have hfac (d : ℕ) : (T ◁ inc d) ≫ g = (build d).val := timeLimit.fac cocone d
  have hgOld : (T ◁ i) ≫ g = old := by
    calc
      (T ◁ i) ≫ g = (T ◁ (isoBot.inv ≫ inc 0)) ≫ g :=
        congrArg (fun j : K ⟶ P ↦ (T ◁ j) ≫ g) hIso.symm
      _ = old := by
        rw [whiskerLeft_comp_assoc, hfac]
        change (T ◁ isoBot.inv) ≫ (T ◁ isoBot.hom) ≫ old = old
        rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  refine ⟨g, hgOld, ?_, ?_⟩
  · apply (isColimitOfPreserves (tensorLeft H) rcc.isColimit).hom_ext
    intro d
    change (H ◁ inc d) ≫ (j ▷ P) ≫ g = F d
    rw [whisker_exchange_assoc, hfac]
    exact (build d).property.1
  · apply timeLimit.hom_ext
    intro d
    change (T ◁ inc d) ≫ g ≫ q = (T ◁ inc d) ≫ base
    rw [← Category.assoc, hfac]
    exact (build d).property.2

end Cellwise

/-! ### Vertical first outer two-horns -/

section Vertical

open PointwiseFirstOuterHorn

variable {X S : SSet.{u}}

private theorem tensor_boundary_zero_hom_ext {Y Z : SSet.{u}}
    (f g : Y ⊗ (boundary 0 : SSet.{u}) ⟶ Z) : f = g := by
  ext _ ⟨y, ⟨x, hx⟩⟩
  simp at hx

private theorem firstOuterHornInitialEdge_zero :
    firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
  apply (cancel_mono (horn 2 0).ι).mp
  rw [firstOuterHornInitialEdge_ι, horn.ι_ι]
  congr 1
  ext i : 3
  fin_cases i <;> rfl

/-- The initial edge of the first outer two-horn over the constant edge at vertex zero. -/
private def prismHornCorner (n : ℕ) : ((horn 2 0 : SSet.{u}) ⊗ Δ[n]) _⦋1⦌ :=
  (SSet.yonedaEquiv (firstOuterHornInitialEdge 0),
    (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))

private theorem prismHornCorner_ι (n : ℕ) :
    (Subcomplex.unionProd.ι₂ (horn 2 0) (boundary (n + 1))).app (op ⦋1⦌)
        (prismHornCorner.{u} (n + 1)) = firstOuterHornPrismCorner 1 n := by
  apply Subtype.ext
  rw [firstOuterHornPrismCorner_val]
  apply Prod.ext
  · change (horn 2 0).ι.app _ (SSet.yonedaEquiv (firstOuterHornInitialEdge 0)) = _
    rw [← SSet.yonedaEquiv_comp, firstOuterHornInitialEdge_ι, SSet.yonedaEquiv_map]
  · rfl

/-- The edge of a family of first outer two-horns at a vertex of the parameter, written as a
value of the family. -/
private theorem initialEdge_atVertex {P : SSet.{u}} (f : (horn 2 0 : SSet.{u}) ⊗ P ⟶ X)
    (a : P _⦋0⦌) :
    SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ atVertex (horn 2 0 : SSet.{u}) a ≫ f) =
      f.app (op ⦋1⦌) (SSet.yonedaEquiv (firstOuterHornInitialEdge 0),
        P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) := by
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- The cell step over a vertex: a first outer two-horn in the fiber of an inner fibration
whose initial edge is an equivalence of that fiber has a filler in the fiber. -/
private theorem exists_vertical_cell_zero (p : X ⟶ S) [InnerFibration p]
    (τ : (Δ[0] : SSet.{u}) ⟶ S) (h : (horn 2 0 : SSet.{u}) ⊗ Δ[0] ⟶ X)
    (hh : h ≫ p = snd _ _ ≫ τ)
    (hEdge : IsFiberEquivalence p (SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫
      atVertex (horn 2 0 : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) ≫ h))) :
    ∃ d : (Δ[2] : SSet.{u}) ⊗ Δ[0] ⟶ X,
      ((horn 2 0).ι ▷ (Δ[0] : SSet.{u})) ≫ d = h ∧ d ≫ p = snd _ _ ≫ τ := by
  let H : SSet.{u} := horn 2 0
  let Q := pullback p τ
  let π₁ : Q ⟶ X := pullback.fst p τ
  let π₂ : Q ⟶ Δ[0] := pullback.snd p τ
  have pb : IsPullback π₁ π₂ p τ := IsPullback.of_hasPullback p τ
  have : InnerFibration π₂ := (innerFibration_iff _).2
    (innerFibrations.of_isPullback pb ((innerFibration_iff p).1 inferInstance))
  have : Q.Quasicategory := quasicategory_of_innerFibration_stdSimplex π₂
  let a : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let h' : H ⊗ Δ[0] ⟶ Q := pullback.lift h (snd _ _) hh
  have hh' : h' ≫ π₁ = h := pullback.lift_fst _ _ _
  let φ : H ⟶ Q := atVertex H a ≫ h'
  have hφ : fst H (Δ[0] : SSet.{u}) ≫ atVertex H a = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [atVertex]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ φ))).InvStruct := by
    apply (isFiberEquivalence_iff_of_stdSimplex π₂ _).1
    refine IsFiberEquivalence.of_isPullback pb (t := a)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [← SSet.yonedaEquiv_comp]
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, hh']
    exact hEdge
  obtain ⟨g, hg⟩ := exists_firstOuterHornExtension_of_invStruct 0 φ hInv
  refine ⟨fst _ _ ≫ g ≫ π₁, ?_, ?_⟩
  · rw [whiskerRight_fst_assoc]
    change fst H _ ≫ (horn 2 0).ι ≫ g ≫ π₁ = h
    rw [← Category.assoc ((horn 2 0).ι), hg]
    dsimp only [φ]
    rw [Category.assoc, hh', ← Category.assoc, hφ, Category.id_comp]
  · rw [Category.assoc, Category.assoc, pb.w, ← Category.assoc, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The cell step in positive dimension: after base change to the simplex, the total space is
a quasicategory in which the corner edge is invertible, and the first outer horn prism lifts. -/
private theorem exists_vertical_cell_succ (p : X ⟶ S) [InnerFibration p] (n : ℕ)
    (τ : (Δ[n + 1] : SSet.{u}) ⟶ S) (h : (horn 2 0 : SSet.{u}) ⊗ Δ[n + 1] ⟶ X)
    (d₀ : (Δ[2] : SSet.{u}) ⊗ (boundary (n + 1) : SSet.{u}) ⟶ X)
    (hd : ((horn 2 0).ι ▷ (boundary (n + 1) : SSet.{u})) ≫ d₀ =
      ((horn 2 0 : SSet.{u}) ◁ (boundary (n + 1)).ι) ≫ h)
    (hh : h ≫ p = snd _ _ ≫ τ) (hd₀ : d₀ ≫ p = snd _ _ ≫ (boundary (n + 1)).ι ≫ τ)
    (hEdge : IsFiberEquivalence p (h.app (op ⦋1⦌) (prismHornCorner (n + 1)))) :
    ∃ d : (Δ[2] : SSet.{u}) ⊗ Δ[n + 1] ⟶ X,
      ((Δ[2] : SSet.{u}) ◁ (boundary (n + 1)).ι) ≫ d = d₀ ∧
      ((horn 2 0).ι ▷ (Δ[n + 1] : SSet.{u})) ≫ d = h ∧ d ≫ p = snd _ _ ≫ τ := by
  let H := horn.{u} 2 0
  let B := boundary.{u} (n + 1)
  let Q := pullback p τ
  let π₁ : Q ⟶ X := pullback.fst p τ
  let π₂ : Q ⟶ Δ[n + 1] := pullback.snd p τ
  have pb : IsPullback π₁ π₂ p τ := IsPullback.of_hasPullback p τ
  have : InnerFibration π₂ := (innerFibration_iff _).2
    (innerFibrations.of_isPullback pb ((innerFibration_iff p).1 inferInstance))
  have : (Δ[n + 1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex (n + 1)
  let h' : (H : SSet.{u}) ⊗ Δ[n + 1] ⟶ Q := pullback.lift h (snd _ _) hh
  let d₀' : (Δ[2] : SSet.{u}) ⊗ (B : SSet.{u}) ⟶ Q :=
    pullback.lift d₀ (snd _ _ ≫ B.ι) (by rw [hd₀, Category.assoc])
  have hh' : h' ≫ π₁ = h := pullback.lift_fst _ _ _
  have hh'' : h' ≫ π₂ = snd _ _ := pullback.lift_snd _ _ _
  have hd' : d₀' ≫ π₁ = d₀ := pullback.lift_fst _ _ _
  have hd'' : d₀' ≫ π₂ = snd _ _ ≫ B.ι := pullback.lift_snd _ _ _
  let prism := Subcomplex.unionProd.isPushout H B
  have compatible : (H.ι ▷ (B : SSet.{u})) ≫ d₀' = ((H : SSet.{u}) ◁ B.ι) ≫ h' := by
    apply pb.hom_ext
    · rw [Category.assoc, Category.assoc, hd', hh']
      exact hd
    · rw [Category.assoc, Category.assoc, hd'', hh'', whiskerRight_snd_assoc, whiskerLeft_snd]
  let side := prism.desc d₀' h' compatible
  have sq : CommSq side (H.unionProd B).ι π₂ (snd _ _) := ⟨by
    apply prism.hom_ext
    · rw [prism.inl_desc_assoc, hd'']
      rw [Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_snd]
    · rw [prism.inr_desc_assoc, hh'']
      rw [Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_snd]⟩
  have hside : side.app (op ⦋1⦌) (firstOuterHornPrismCorner 1 n) =
      h'.app _ (prismHornCorner (n + 1)) := by
    rw [← prismHornCorner_ι]
    exact ConcreteCategory.congr_hom (congr_app (prism.inr_desc d₀' h' compatible) (op ⦋1⦌)) _
  have hInv : Nonempty
      (Edge.mk' (side.app (op ⦋1⦌) (firstOuterHornPrismCorner 1 n))).InvStruct := by
    rw [hside]
    apply (isFiberEquivalence_iff_of_stdSimplex π₂ _).1
    refine IsFiberEquivalence.of_isPullback pb (t := stdSimplex.obj₀Equiv.symm 0) ?_ ?_
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change (h' ≫ π₂).app _ _ = _
      rw [hh'']
      rfl
    · change IsFiberEquivalence p ((h' ≫ π₁).app _ _)
      rw [hh']
      exact hEdge
  obtain ⟨fill⟩ := (hasLift_firstOuterHornPrism_of_invStruct π₂ 1 n sq hInv).exists_lift
  refine ⟨fill.l ≫ π₁, ?_, ?_, ?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc, ← Category.assoc (H.unionProd B).ι, fill.fac_left]
    exact (prism.inl_desc_assoc _ _ _ _).trans hd'
  · rw [← Subcomplex.unionProd.ι₂_ι_assoc, ← Category.assoc (H.unionProd B).ι, fill.fac_left]
    exact (prism.inr_desc_assoc _ _ _ _).trans hh'
  · rw [Category.assoc, pb.w, ← Category.assoc, fill.fac_right]

/-- **Vertical first outer two-horn extension.** Let `p : X ⟶ S` be an inner fibration,
`i : A ⟶ B` a monomorphism and `v : B ⟶ S`. A family `Λ[2, 0] ⊗ B ⟶ X` of horns lying over
`v`, with a compatible family of fillers over `A`, extends to a family of fillers
`Δ[2] ⊗ B ⟶ X` lying over `v`, provided the initial edge of the horn at each vertex of `B` is
an equivalence in the fiber of `p`. The base map is constant in the horn direction (see the
module documentation). -/
theorem exists_vertical_firstOuterTwoHorn_extension (p : X ⟶ S) [InnerFibration p]
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (v : B ⟶ S)
    (f : (horn 2 0 : SSet.{u}) ⊗ B ⟶ X) (old : (Δ[2] : SSet.{u}) ⊗ A ⟶ X)
    (hOld : ((horn 2 0).ι ▷ A) ≫ old = ((horn 2 0 : SSet.{u}) ◁ i) ≫ f)
    (hf : f ≫ p = snd _ _ ≫ v) (hold : old ≫ p = snd _ _ ≫ i ≫ v)
    (hEdge : ∀ b : B _⦋0⦌, IsFiberEquivalence p (SSet.yonedaEquiv
      (firstOuterHornInitialEdge 0 ≫ atVertex (horn 2 0 : SSet.{u}) b ≫ f))) :
    ∃ g : (Δ[2] : SSet.{u}) ⊗ B ⟶ X, ((Δ[2] : SSet.{u}) ◁ i) ≫ g = old ∧
      ((horn 2 0).ι ▷ B) ≫ g = f ∧ g ≫ p = snd _ _ ≫ v := by
  let H : SSet.{u} := horn 2 0
  refine exists_extension_of_cells (horn 2 0).ι p i f old (snd _ _ ≫ v) hOld
    (by rw [hold, whiskerLeft_snd_assoc]) ?_
  intro n c d₀ h₁ h₂
  have hh : ((H ◁ c.map) ≫ f) ≫ p = snd _ _ ≫ c.map ≫ v := by
    rw [Category.assoc, hf, whiskerLeft_snd_assoc]
  have corner (a : (Δ[n] : SSet.{u}) _⦋0⦌) : IsFiberEquivalence p (SSet.yonedaEquiv
      (firstOuterHornInitialEdge 0 ≫ atVertex H a ≫ (H ◁ c.map) ≫ f)) := by
    have ha : atVertex H a ≫ (H ◁ c.map) = atVertex H (c.map.app _ a) := by
      simp [atVertex, SSet.const_comp]
    rw [← Category.assoc (atVertex H a), ha]
    exact hEdge _
  cases n with
  | zero =>
    obtain ⟨d, hd, hdp⟩ := exists_vertical_cell_zero p (c.map ≫ v) ((H ◁ c.map) ≫ f) hh
      (corner _)
    exact ⟨d, tensor_boundary_zero_hom_ext _ _, hd, by rw [hdp, whiskerLeft_snd_assoc]⟩
  | succ n =>
    obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_vertical_cell_succ p n (c.map ≫ v) ((H ◁ c.map) ≫ f) d₀
      (by rw [h₁, whiskerLeft_comp_assoc]) hh
      (by rw [h₂, whiskerLeft_snd_assoc, Category.assoc])
      (by
        have := corner (stdSimplex.obj₀Equiv.symm 0)
        rwa [initialEdge_atVertex] at this)
    exact ⟨d, hd₁, hd₂, by rw [hd₃, whiskerLeft_snd_assoc]⟩

end Vertical

/-! ### The fiber of the Leibniz cotensor -/

section Fiber

variable {A B X S : SSet.{u}}

/-- The target `X^A ×_{S^A} S^B` of the Leibniz cotensor of `i : A ⟶ B` and `p : X ⟶ S`. -/
abbrev leibnizTarget (i : A ⟶ B) (p : X ⟶ S) : SSet.{u} :=
  pullback ((ihom A).map p) ((pre i).app S)

/-- The Leibniz cotensor `X^B ⟶ X^A ×_{S^A} S^B` of `i : A ⟶ B` and `p : X ⟶ S`. -/
abbrev leibnizCotensor (i : A ⟶ B) (p : X ⟶ S) : (ihom B).obj X ⟶ leibnizTarget i p :=
  pullback.lift ((pre i).app X) ((ihom B).map p) ((pre i).naturality p).symm

/-- `leibnizCotensor` is the Leibniz pullback of Mathlib for the internal Hom. -/
theorem leibnizCotensor_eq (i : A ⟶ B) (p : X ⟶ S) :
    leibnizCotensor i p =
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π :=
  rfl

private theorem uncurry_diagramPoint {K Y : SSet.{u}} (g : K ⟶ Y) {L : SSet.{u}}
    (t : L ⟶ Δ[0]) : uncurry (t ≫ functionSpaceDiagramPoint g) = fst K L ≫ g := by
  have ht : t = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [ht]
  exact uncurry_functionSpaceDiagramPoint g L

/-- The point `(u, v)` of `X^A ×_{S^A} S^B` given by a commutative square
`u ≫ p = i ≫ v`. -/
@[expose]
def squarePoint (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v) :
    (Δ[0] : SSet.{u}) ⟶ leibnizTarget i p :=
  pullback.lift (functionSpaceDiagramPoint u) (functionSpaceDiagramPoint v) (by
    apply uncurry_injective
    have e₁ := uncurry_diagramPoint u (𝟙 (Δ[0] : SSet.{u}))
    have e₂ := uncurry_diagramPoint v (𝟙 (Δ[0] : SSet.{u}))
    rw [Category.id_comp] at e₁ e₂
    rw [uncurry_natural_right, uncurry_pre_app, e₁, e₂, Category.assoc, h,
      whiskerRight_fst_assoc])

@[simp]
theorem squarePoint_fst (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) :
    squarePoint i p u v h ≫ pullback.fst _ _ = functionSpaceDiagramPoint u :=
  pullback.lift_fst _ _ _

@[simp]
theorem squarePoint_snd (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) :
    squarePoint i p u v h ≫ pullback.snd _ _ = functionSpaceDiagramPoint v :=
  pullback.lift_snd _ _ _

/-- The fiber of `X^B ⟶ X^A ×_{S^A} S^B` over the point `(u, v)`: the strict pullback of the
Leibniz cotensor along that point (HTT §2.3.3, before Definition 2.3.3.1). -/
abbrev relativeFiber (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v) :
    SSet.{u} :=
  pullback (squarePoint i p u v h) (leibnizCotensor i p)

/-- The fiber of the Leibniz cotensor of a monomorphism and an inner fibration is a
quasicategory. -/
theorem relativeFiber_quasicategory (i : A ⟶ B) [Mono i] (p : X ⟶ S) [InnerFibration p]
    (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v) : (relativeFiber i p u v h).Quasicategory := by
  have : InnerFibration (leibnizCotensor i p) := by
    rw [leibnizCotensor_eq]
    exact innerFibration_pullbackObjObjπ _
  have : InnerFibration (pullback.fst (squarePoint i p u v h) (leibnizCotensor i p)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _).flip ((innerFibration_iff _).1 inferInstance))
  exact quasicategory_of_innerFibration_stdSimplex
    (pullback.fst (squarePoint i p u v h) (leibnizCotensor i p))

private theorem relativeFiber_snd_pre (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) :
    pullback.snd (squarePoint i p u v h) (leibnizCotensor i p) ≫ (pre i).app X =
      pullback.fst _ _ ≫ functionSpaceDiagramPoint u := by
  have hπ₁ : leibnizCotensor i p ≫ pullback.fst _ _ = (pre i).app X := pullback.lift_fst _ _ _
  rw [← hπ₁, ← Category.assoc, ← pullback.condition, Category.assoc, squarePoint_fst]

private theorem relativeFiber_snd_map (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) :
    pullback.snd (squarePoint i p u v h) (leibnizCotensor i p) ≫ (ihom B).map p =
      pullback.fst _ _ ≫ functionSpaceDiagramPoint v := by
  have hπ₂ : leibnizCotensor i p ≫ pullback.snd _ _ = (ihom B).map p := pullback.lift_snd _ _ _
  rw [← hπ₂, ← Category.assoc, ← pullback.condition, Category.assoc, squarePoint_snd]

/-- Maps `K ⟶ relativeFiber i p u v h` are the families `B ⊗ K ⟶ X` lying over `v` and
restricting to `u` along `i`. -/
@[expose]
def relativeFamilyEquiv (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v)
    (K : SSet.{u}) :
    (K ⟶ relativeFiber i p u v h) ≃
      {G : B ⊗ K ⟶ X // (i ▷ K) ≫ G = fst A K ≫ u ∧ G ≫ p = fst B K ≫ v} where
  toFun k := ⟨uncurry (k ≫ pullback.snd _ _), by
    rw [← uncurry_pre_app, Category.assoc, relativeFiber_snd_pre, ← Category.assoc]
    exact uncurry_diagramPoint u _, by
    rw [← uncurry_natural_right, Category.assoc, relativeFiber_snd_map, ← Category.assoc]
    exact uncurry_diagramPoint v _⟩
  invFun G := pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (curry G.val) (by
    have hπ₁ : leibnizCotensor i p ≫ pullback.fst _ _ = (pre i).app X := pullback.lift_fst _ _ _
    have hπ₂ : leibnizCotensor i p ≫ pullback.snd _ _ = (ihom B).map p := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, squarePoint_fst, hπ₁]
      apply uncurry_injective
      rw [uncurry_diagramPoint, uncurry_pre_app, uncurry_curry, G.property.1]
    · rw [Category.assoc, Category.assoc, squarePoint_snd, hπ₂]
      apply uncurry_injective
      rw [uncurry_diagramPoint, uncurry_natural_right, uncurry_curry, G.property.2])
  left_inv k := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [pullback.lift_snd, curry_uncurry]
  right_inv G := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.snd _ _) = G.val
    rw [pullback.lift_snd, uncurry_curry]

theorem relativeFamilyEquiv_natural (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) {K L : SSet.{u}} (t : L ⟶ K) (k : K ⟶ relativeFiber i p u v h) :
    ((relativeFamilyEquiv i p u v h L) (t ≫ k)).val =
      (B ◁ t) ≫ ((relativeFamilyEquiv i p u v h K) k).val := by
  change uncurry ((t ≫ k) ≫ pullback.snd _ _) = _
  rw [Category.assoc, uncurry_natural_left]
  rfl

/-- The point of the fiber given by a filler `f` of the square. -/
@[expose]
def relativePoint (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (f : B ⟶ X)
    (hu : i ≫ f = u) (hv : f ≫ p = v) :
    (Δ[0] : SSet.{u}) ⟶ relativeFiber i p u v (by rw [← hu, ← hv, Category.assoc]) :=
  (relativeFamilyEquiv i p u v _ Δ[0]).symm ⟨fst B Δ[0] ≫ f, by
    rw [whiskerRight_fst_assoc, hu], by rw [Category.assoc, hv]⟩

theorem relativePoint_family (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (f : B ⟶ X)
    (hu : i ≫ f = u) (hv : f ≫ p = v) :
    ((relativeFamilyEquiv i p u v _ Δ[0]) (relativePoint i p u v f hu hv)).val =
      fst B Δ[0] ≫ f :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The second projection of the point of a filler is its diagram point in `X^B`. -/
theorem relativePoint_snd (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (f : B ⟶ X)
    (hu : i ≫ f = u) (hv : f ≫ p = v) :
    relativePoint i p u v f hu hv ≫ pullback.snd _ _ = functionSpaceDiagramPoint f := by
  apply uncurry_injective
  have := uncurry_diagramPoint f (𝟙 (Δ[0] : SSet.{u}))
  rw [Category.id_comp] at this
  rw [this]
  exact relativePoint_family i p u v f hu hv

end Fiber

/-! ### Equivalences of the fiber are the fiberwise equivalences -/

section Comparison

open PointwiseFirstOuterHorn

variable {A B X S : SSet.{u}}

private theorem comp_evaluation {K P Q : SSet.{u}} (m : K ⟶ (ihom P).obj Q) (a : P _⦋0⦌) :
    m ≫ PointwiseIsomorphisms.evaluation P Q a = lift (SSet.const a) (𝟙 K) ≫ uncurry m := by
  rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const,
    Category.comp_id, uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.id_comp]

private theorem isIso_homMk_mk'_iff {D : SSet.{u}} {x y : D _⦋0⦌} (e : D.Edge x y) :
    IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  have h (s : D _⦋1⦌) {a b : D _⦋0⦌} (ha : D.δ 1 s = a) (hb : D.δ 0 s = b) :
      IsIso (homMk (Edge.mk' s)) ↔ IsIso (homMk (Edge.mk s ha hb)) := by
    subst a
    subst b
    rfl
  exact (h e.edge e.src_eq e.tgt_eq).trans (Iff.of_eq (congrArg (fun q ↦ IsIso (homMk q))
    (Edge.ext rfl : Edge.mk e.edge e.src_eq e.tgt_eq = e)))

/-- The fiber of `p` over a vertex, as a strict pullback. -/
private abbrev vertexFiber (p : X ⟶ S) (s : S _⦋0⦌) : SSet.{u} :=
  pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)

private theorem vertexFiber_quasicategory (p : X ⟶ S) [InnerFibration p] (s : S _⦋0⦌) :
    (vertexFiber p s).Quasicategory := by
  have : InnerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff p).1 inferInstance))
  exact quasicategory_of_innerFibration_stdSimplex
    (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))

private theorem relativeFiber_evaluation_comp (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) (b : B _⦋0⦌) :
    (pullback.snd (squarePoint i p u v h) (leibnizCotensor i p) ≫
      PointwiseIsomorphisms.evaluation B X b) ≫ p = SSet.const (v.app _ b) := by
  have hG := ((relativeFamilyEquiv i p u v h _) (𝟙 (relativeFiber i p u v h))).property.2
  change uncurry (𝟙 _ ≫ pullback.snd _ _) ≫ p = _ at hG
  rw [Category.id_comp] at hG
  rw [comp_evaluation, Category.assoc, hG, lift_fst_assoc, SSet.const_comp]

/-- Evaluation of the fiber of the Leibniz cotensor at a vertex `b` of `B`, with values in the
fiber of `p` over `v(b)`. -/
private def fiberEvaluation (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) (b : B _⦋0⦌) :
    relativeFiber i p u v h ⟶ vertexFiber p (v.app _ b) :=
  pullback.lift (pullback.snd _ _ ≫ PointwiseIsomorphisms.evaluation B X b)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [relativeFiber_evaluation_comp, SSet.comp_const])

private theorem fiberEvaluation_fst (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) (b : B _⦋0⦌) :
    fiberEvaluation i p u v h b ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ PointwiseIsomorphisms.evaluation B X b :=
  pullback.lift_fst _ _ _

/-- The image of an edge of the fiber under evaluation at `b` is its track at `b`. -/
private theorem fiberEvaluation_edge (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) (b : B _⦋0⦌) (e : (relativeFiber i p u v h) _⦋1⦌) :
    (pullback.fst p (SSet.const (v.app _ b) : (Δ[0] : SSet.{u}) ⟶ S)).app _
        ((fiberEvaluation i p u v h b).app _ e) =
      cylinderEdge ((relativeFamilyEquiv i p u v h Δ[1]) (SSet.yonedaEquiv.symm e)).val b := by
  change (fiberEvaluation i p u v h b ≫ pullback.fst _ _).app _ e = _
  rw [fiberEvaluation_fst, cylinderEdge]
  change _ = SSet.yonedaEquiv (lift (SSet.const b) (𝟙 _) ≫
    uncurry (SSet.yonedaEquiv.symm e ≫ pullback.snd _ _))
  rw [← comp_evaluation, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- An edge of the fiber has an equivalence of the fiber of `p` as its track at `b` exactly
when its evaluation at `b` is invertible in the fiber of `p` over `v(b)`. -/
private theorem isFiberEquivalence_track_iff (i : A ⟶ B) (p : X ⟶ S) [InnerFibration p]
    (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v) (b : B _⦋0⦌)
    {x y : (relativeFiber i p u v h) _⦋0⦌} (e : (relativeFiber i p u v h).Edge x y) :
    IsFiberEquivalence p (cylinderEdge
        ((relativeFamilyEquiv i p u v h Δ[1]) (SSet.yonedaEquiv.symm e.edge)).val b) ↔
      IsIso (homMk (e.map (fiberEvaluation i p u v h b))) := by
  have : (vertexFiber p (v.app _ b)).Quasicategory := vertexFiber_quasicategory p _
  let π₁ := pullback.fst p (SSet.const (v.app _ b) : (Δ[0] : SSet.{u}) ⟶ S)
  let π₂ := pullback.snd p (SSet.const (v.app _ b) : (Δ[0] : SSet.{u}) ⟶ S)
  have pb : IsPullback π₁ π₂ p (SSet.const (v.app _ b)) := IsPullback.of_hasPullback _ _
  rw [← fiberEvaluation_edge, ← isIso_homMk_mk'_iff, isIso_homMk_iff_nonempty_invStruct]
  constructor
  · intro hE
    exact (isFiberEquivalence_iff_of_stdSimplex π₂ _).1
      (IsFiberEquivalence.of_isPullback pb (t := stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) hE)
  · intro hI
    refine (isFiberEquivalence_iff_exists_map p _).2
      ⟨_, π₁, v.app _ b, _, ?_, rfl, hI⟩
    rw [pb.w, SSet.comp_const]

/-- A first outer two-horn in the fiber whose initial edge has fiberwise invertible tracks has
a filler in the fiber. -/
private theorem exists_horn_extension (i : A ⟶ B) [Mono i] (p : X ⟶ S) [InnerFibration p]
    (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v)
    (f₀ : (horn 2 0 : SSet.{u}) ⟶ relativeFiber i p u v h)
    (hE : ∀ b : B _⦋0⦌, IsFiberEquivalence p
      (cylinderEdge ((relativeFamilyEquiv i p u v h Δ[1]) (horn₂₀.ι₀₁ ≫ f₀)).val b)) :
    ∃ g : (Δ[2] : SSet.{u}) ⟶ relativeFiber i p u v h, (horn 2 0).ι ≫ g = f₀ := by
  let H : SSet.{u} := horn 2 0
  let G₀ := (relativeFamilyEquiv i p u v h H) f₀
  let Gh : H ⊗ B ⟶ X := (β_ H B).hom ≫ G₀.val
  have hGh : Gh ≫ p = snd _ _ ≫ v := by
    rw [Category.assoc, G₀.property.2, braiding_hom_fst_assoc]
  have hOld : ((horn 2 0).ι ▷ A) ≫ snd (Δ[2] : SSet.{u}) A ≫ u = (H ◁ i) ≫ Gh := by
    rw [whiskerRight_snd_assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right,
      Category.assoc, G₀.property.1, braiding_hom_fst_assoc]
  have hEdge (b : B _⦋0⦌) : IsFiberEquivalence p (SSet.yonedaEquiv
      (firstOuterHornInitialEdge 0 ≫ atVertex H b ≫ Gh)) := by
    have hb := hE b
    rw [relativeFamilyEquiv_natural, cylinderEdge] at hb
    have e : firstOuterHornInitialEdge 0 ≫ atVertex H b ≫ Gh =
        lift (SSet.const b) (𝟙 _) ≫ (B ◁ horn₂₀.ι₀₁) ≫ G₀.val := by
      rw [firstOuterHornInitialEdge_zero]
      simp only [Gh, ← Category.assoc]
      congr 1
    rw [e]
    exact hb
  obtain ⟨g', hg₁, hg₂, hg₃⟩ := exists_vertical_firstOuterTwoHorn_extension p i v Gh
    (snd _ _ ≫ u) hOld hGh (by rw [Category.assoc, h]) hEdge
  let G₂ : B ⊗ Δ[2] ⟶ X := (β_ B (Δ[2] : SSet.{u})).hom ≫ g'
  let t := (relativeFamilyEquiv i p u v h Δ[2]).symm ⟨G₂, by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, hg₁,
      braiding_hom_snd_assoc], by rw [Category.assoc, hg₃, braiding_hom_snd_assoc]⟩
  refine ⟨t, ?_⟩
  apply (relativeFamilyEquiv i p u v h H).injective
  apply Subtype.ext
  rw [relativeFamilyEquiv_natural]
  have ht : ((relativeFamilyEquiv i p u v h Δ[2]) t).val = G₂ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [ht]
  change (B ◁ (horn 2 0).ι) ≫ (β_ B (Δ[2] : SSet.{u})).hom ≫ g' = G₀.val
  rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, hg₂]
  change (β_ B H).hom ≫ (β_ H B).hom ≫ G₀.val = G₀.val
  rw [SymmetricCategory.symmetry_assoc]

private theorem exists_leftInverseTriangle (i : A ⟶ B) [Mono i] (p : X ⟶ S) [InnerFibration p]
    (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v)
    {x y : (relativeFiber i p u v h) _⦋0⦌} (e : (relativeFiber i p u v h).Edge x y)
    (hE : ∀ b : B _⦋0⦌, IsFiberEquivalence p (cylinderEdge
      ((relativeFamilyEquiv i p u v h Δ[1]) (SSet.yonedaEquiv.symm e.edge)).val b)) :
    ∃ g : (relativeFiber i p u v h).Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) := by
  let K := relativeFiber i p u v h
  let e₀₁ := SSet.yonedaEquiv.symm e.edge
  let e₀₂ := SSet.yonedaEquiv.symm (Edge.id x).edge
  have sharedSource : stdSimplex.δ (1 : Fin 2) ≫ e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ e₀₂ := by
    simp only [e₀₁, e₀₂, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]
  let f := horn₂₀.isPushout.desc e₀₁ e₀₂ sharedSource
  have hf₀₁ : horn₂₀.ι₀₁ ≫ f = e₀₁ := horn₂₀.isPushout.inl_desc _ _ _
  have hf₀₂ : horn₂₀.ι₀₂ ≫ f = e₀₂ := horn₂₀.isPushout.inr_desc _ _ _
  obtain ⟨G, hG⟩ := exists_horn_extension i p u v h f (by rw [hf₀₁]; exact hE)
  let s : K _⦋2⦌ := SSet.yonedaEquiv G
  have h₂ : K.δ 2 s = e.edge := by
    dsimp only [s]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) (2 : Fin 3) (by decide),
      Category.assoc, hG]
    exact (SSet.yonedaEquiv.eq_symm_apply).mp hf₀₁
  have h₁ : K.δ 1 s = (Edge.id x).edge := by
    dsimp only [s]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) (1 : Fin 3) (by decide),
      Category.assoc, hG]
    exact (SSet.yonedaEquiv.eq_symm_apply).mp hf₀₂
  have hSource : K.δ 1 (K.δ 0 s) = y := by
    have face : K.δ 1 (K.δ 0 s) = K.δ 0 (K.δ 2 s) := by
      exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ K (show (0 : Fin 2) ≤ 1 by decide)) s).symm
    rw [face, h₂, e.tgt_eq]
  have hTarget : K.δ 0 (K.δ 0 s) = x := by
    have face : K.δ 0 (K.δ 0 s) = K.δ 0 (K.δ 1 s) := by
      exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self (i := (0 : Fin 2)) K) s
    rw [face, h₁, Edge.tgt_eq]
  exact ⟨Edge.mk (K.δ 0 s) hSource hTarget, ⟨Edge.CompStruct.mk s h₂ rfl h₁⟩⟩

/-- **Equivalences in the fiber of the Leibniz cotensor.** For an inner fibration `p` and a
monomorphism `i`, an edge of the fiber of `X^B ⟶ X^A ×_{S^A} S^B` over `(u, v)` is an
equivalence of that quasicategory if and only if its track at every vertex `b` of `B` is an
equivalence in the fiber of `p` over `v(b)`. -/
theorem isIso_homMk_iff_isFiberEquivalence (i : A ⟶ B) [Mono i] (p : X ⟶ S) [InnerFibration p]
    (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v)
    {x y : (relativeFiber i p u v h) _⦋0⦌} (e : (relativeFiber i p u v h).Edge x y) :
    IsIso (homMk e) ↔ ∀ b : B _⦋0⦌, IsFiberEquivalence p (cylinderEdge
      ((relativeFamilyEquiv i p u v h Δ[1]) (SSet.yonedaEquiv.symm e.edge)).val b) := by
  constructor
  · intro hi b
    rw [isFiberEquivalence_track_iff]
    change IsIso ((mapHomotopyCategory (fiberEvaluation i p u v h b)).map (homMk e))
    infer_instance
  · intro hE
    obtain ⟨g, ⟨l⟩⟩ := exists_leftInverseTriangle i p u v h e hE
    have hg (b : B _⦋0⦌) : IsFiberEquivalence p (cylinderEdge
        ((relativeFamilyEquiv i p u v h Δ[1]) (SSet.yonedaEquiv.symm g.edge)).val b) := by
      rw [isFiberEquivalence_track_iff]
      have := (isFiberEquivalence_track_iff i p u v h b e).1 (hE b)
      apply isIso_of_hom_comp_eq_id (homMk (e.map (fiberEvaluation i p u v h b)))
      simpa only [Edge.map_id, homMk_id] using
        homMk_comp_homMk (l.map (fiberEvaluation i p u v h b))
    obtain ⟨k, ⟨r⟩⟩ := exists_leftInverseTriangle i p u v h g hg
    have el : homMk e ≫ homMk g = 𝟙 _ := (homMk_comp_homMk l).trans (homMk_id _)
    have gr : homMk g ≫ homMk k = 𝟙 _ := (homMk_comp_homMk r).trans (homMk_id _)
    have eq : homMk e = homMk k := by
      calc
        homMk e = homMk e ≫ (homMk g ≫ homMk k) := by rw [gr, Category.comp_id]
        _ = homMk k := by rw [← Category.assoc, el, Category.id_comp]
    exact ⟨⟨homMk g, el, eq ▸ gr⟩⟩

end Comparison

/-! ### The two descriptions of relative homotopy -/

section Main

open RelativeHomotopyStrictFiber

variable {A B X S : SSet.{u}}

/-- The initial endpoint of an edge of the fiber is the point of a filler `f` if and only if
the corresponding cylinder starts at `f`. -/
theorem source_iff (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (f : B ⟶ X)
    (hu : i ≫ f = u) (hv : f ≫ p = v)
    (k : (Δ[1] : SSet.{u}) ⟶ relativeFiber i p u v (by rw [← hu, ← hv, Category.assoc])) :
    stdSimplex.δ (1 : Fin 2) ≫ k = relativePoint i p u v f hu hv ↔
      ι₀ ≫ ((relativeFamilyEquiv i p u v _ Δ[1]) k).val = f := by
  have hk : ((relativeFamilyEquiv i p u v _ Δ[0]) (stdSimplex.δ (1 : Fin 2) ≫ k)).val =
      fst B Δ[0] ≫ ι₀ ≫ ((relativeFamilyEquiv i p u v _ Δ[1]) k).val := by
    change uncurry ((stdSimplex.δ (1 : Fin 2) ≫ k) ≫ pullback.snd _ _) = _
    rw [Category.assoc]
    exact uncurry_face_source _
  constructor
  · intro h
    have h' := congrArg (fun z => ((relativeFamilyEquiv i p u v _ Δ[0]) z).val) h
    rw [hk, relativePoint_family] at h'
    exact cancelPoint h'
  · intro h
    apply (relativeFamilyEquiv i p u v _ Δ[0]).injective
    apply Subtype.ext
    rw [hk, relativePoint_family, h]

/-- The final endpoint of an edge of the fiber is the point of a filler `g` if and only if
the corresponding cylinder ends at `g`. -/
theorem target_iff (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S) (g : B ⟶ X)
    (hu : i ≫ g = u) (hv : g ≫ p = v)
    (k : (Δ[1] : SSet.{u}) ⟶ relativeFiber i p u v (by rw [← hu, ← hv, Category.assoc])) :
    stdSimplex.δ (0 : Fin 2) ≫ k = relativePoint i p u v g hu hv ↔
      ι₁ ≫ ((relativeFamilyEquiv i p u v _ Δ[1]) k).val = g := by
  have hk : ((relativeFamilyEquiv i p u v _ Δ[0]) (stdSimplex.δ (0 : Fin 2) ≫ k)).val =
      fst B Δ[0] ≫ ι₁ ≫ ((relativeFamilyEquiv i p u v _ Δ[1]) k).val := by
    change uncurry ((stdSimplex.δ (0 : Fin 2) ≫ k) ≫ pullback.snd _ _) = _
    rw [Category.assoc]
    exact uncurry_face_target _
  constructor
  · intro h
    have h' := congrArg (fun z => ((relativeFamilyEquiv i p u v _ Δ[0]) z).val) h
    rw [hk, relativePoint_family] at h'
    exact cancelPoint h'
  · intro h
    apply (relativeFamilyEquiv i p u v _ Δ[0]).injective
    apply Subtype.ext
    rw [hk, relativePoint_family, h]

/-- **HTT §2.3.3, the paragraph before Definition 2.3.3.1 (April 9, 2017, printed p. 101), for
a monomorphism `i`.** Let `p : X ⟶ S` be an inner fibration, `i : A ⟶ B` a monomorphism, and
`f, g : B ⟶ X` two fillers of the square `u : A ⟶ X`, `v : B ⟶ S`. Then `f` and `g` are
homotopic relative to `A` over `S` in the sense of the cylinder description
(`IsHomotopicRelOver`) if and only if they are equivalent as objects of the fiber of
`X^B ⟶ X^A ×_{S^A} S^B` over `(u, v)`: their points are isomorphic in the homotopy category of
the quasicategory `relativeFiber i p u v _`. The source does not assume that `i` is a
monomorphism; `isHomotopicRelOver_iff_relativeFiber_iso_of_hom` removes the hypothesis. -/
theorem isHomotopicRelOver_iff_relativeFiber_iso (i : A ⟶ B) [Mono i] (p : X ⟶ S)
    [InnerFibration p] (u : A ⟶ X) (v : B ⟶ S) (f g : B ⟶ X)
    (hf : i ≫ f = u) (hf' : f ≫ p = v) (hg : i ≫ g = u) (hg' : g ≫ p = v) :
    IsHomotopicRelOver p i u v f g ↔
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (relativePoint i p u v f hf hf')) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (relativePoint i p u v g hg hg'))) := by
  have h : u ≫ p = i ≫ v := by rw [← hf, ← hf', Category.assoc]
  have : (relativeFiber i p u v h).Quasicategory := relativeFiber_quasicategory i p u v h
  rw [points_iso_iff_edge (relativePoint i p u v f hf hf') (relativePoint i p u v g hg hg')]
  constructor
  · rintro ⟨H, h₀, h₁, hp, hi, hE⟩
    let k := (relativeFamilyEquiv i p u v h Δ[1]).symm ⟨H, hi, hp⟩
    have hk : ((relativeFamilyEquiv i p u v h Δ[1]) k).val = H :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine ⟨k, (source_iff i p u v f hf hf' k).2 (hk ▸ h₀),
      (target_iff i p u v g hg hg' k).2 (hk ▸ h₁), ?_⟩
    rw [isIso_homMk_iff_isFiberEquivalence i p u v h]
    intro b
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, hk]
    exact hE b
  · rintro ⟨k, h₀, h₁, hk⟩
    rw [isIso_homMk_iff_isFiberEquivalence i p u v h] at hk
    refine ⟨((relativeFamilyEquiv i p u v h Δ[1]) k).val,
      (source_iff i p u v f hf hf' k).1 h₀, (target_iff i p u v g hg hg' k).1 h₁,
      ((relativeFamilyEquiv i p u v h Δ[1]) k).property.2,
      ((relativeFamilyEquiv i p u v h Δ[1]) k).property.1, fun b ↦ ?_⟩
    have := hk b
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at this

/-- Both ends of a relative homotopy fill the square. -/
theorem _root_.HigherToposTheory.IsHomotopicRelOver.fills {p : X ⟶ S} {i : A ⟶ B} {u : A ⟶ X} {v : B ⟶ S} {f g : B ⟶ X}
    (h : IsHomotopicRelOver p i u v f g) :
    (i ≫ f = u ∧ f ≫ p = v) ∧ (i ≫ g = u ∧ g ≫ p = v) := by
  obtain ⟨H, rfl, rfl, hp, hi, -⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hi, ι₀_fst_assoc]
  · rw [Category.assoc, hp, ι₀_fst_assoc]
  · rw [← ι₁_comp_assoc, hi, ι₁_fst_assoc]
  · rw [Category.assoc, hp, ι₁_fst_assoc]

/-- For an inner fibration and a monomorphism, homotopy relative to `A` over `S` is symmetric
(HTT §2.3.3: it is equivalence of objects in a quasicategory). -/
theorem _root_.HigherToposTheory.IsHomotopicRelOver.symm_of_innerFibration {p : X ⟶ S}
    [InnerFibration p] {i : A ⟶ B} [Mono i] {u : A ⟶ X} {v : B ⟶ S} {f g : B ⟶ X}
    (h : IsHomotopicRelOver p i u v f g) : IsHomotopicRelOver p i u v g f := by
  obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := h.fills
  obtain ⟨e⟩ := (isHomotopicRelOver_iff_relativeFiber_iso i p u v f g hf hf' hg hg').1 h
  exact (isHomotopicRelOver_iff_relativeFiber_iso i p u v g f hg hg' hf hf').2 ⟨e.symm⟩

/-- For an inner fibration and a monomorphism, homotopy relative to `A` over `S` is
transitive. -/
theorem _root_.HigherToposTheory.IsHomotopicRelOver.trans_of_innerFibration {p : X ⟶ S}
    [InnerFibration p] {i : A ⟶ B} [Mono i] {u : A ⟶ X} {v : B ⟶ S} {f g k : B ⟶ X}
    (h₁ : IsHomotopicRelOver p i u v f g) (h₂ : IsHomotopicRelOver p i u v g k) :
    IsHomotopicRelOver p i u v f k := by
  obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := h₁.fills
  obtain ⟨-, hk, hk'⟩ := h₂.fills
  obtain ⟨e₁⟩ := (isHomotopicRelOver_iff_relativeFiber_iso i p u v f g hf hf' hg hg').1 h₁
  obtain ⟨e₂⟩ := (isHomotopicRelOver_iff_relativeFiber_iso i p u v g k hg hg' hk hk').1 h₂
  exact (isHomotopicRelOver_iff_relativeFiber_iso i p u v f k hf hf' hk hk').2 ⟨e₁ ≪≫ e₂⟩

/-- For an inner fibration `p` and a monomorphism `i`, homotopy relative to `A` over `S` is an
equivalence relation on the fillers of a square `u : A ⟶ X`, `v : B ⟶ S`. This extends
`isHomotopicRelBoundary_equivalence` from boundary inclusions to all monomorphisms. -/
theorem isHomotopicRelOver_equivalence (p : X ⟶ S) [InnerFibration p] (i : A ⟶ B) [Mono i]
    (u : A ⟶ X) (v : B ⟶ S) :
    Equivalence fun f g : {f : B ⟶ X // i ≫ f = u ∧ f ≫ p = v} ↦
      IsHomotopicRelOver p i u v f.val g.val where
  refl f := by
    obtain ⟨f, rfl, rfl⟩ := f
    exact IsHomotopicRelOver.refl p i f
  symm h := h.symm_of_innerFibration
  trans h₁ h₂ := h₁.trans_of_innerFibration h₂

end Main

/-! ### Arbitrary maps `i`, by reduction to the image -/

section Image

variable {A I B X S : SSet.{u}}

private theorem epi_whiskerRight (e : A ⟶ I) [Epi e] (K : SSet.{u}) : Epi (e ▷ K) := by
  have : Epi (K ◁ e) := (tensorLeft K).map_epi e
  have h : e ▷ K = (β_ A K).hom ≫ (K ◁ e) ≫ (β_ K I).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry,
      Category.comp_id]
  rw [h]
  infer_instance

/-- Along an epimorphism `e : A ⟶ I`, a family restricts along `e ≫ m` to the constant family
at `e ≫ w` if and only if it restricts along `m` to the constant family at `w`. -/
theorem restriction_iff_of_epi (e : A ⟶ I) [Epi e] (m : I ⟶ B) (w : I ⟶ X) {K : SSet.{u}}
    (G : B ⊗ K ⟶ X) :
    ((e ≫ m) ▷ K) ≫ G = fst A K ≫ e ≫ w ↔ (m ▷ K) ≫ G = fst I K ≫ w := by
  have := epi_whiskerRight e K
  rw [comp_whiskerRight, Category.assoc, ← whiskerRight_fst_assoc e K, cancel_epi]

/-- Homotopy relative to `A` over `S` along `e ≫ m`, for an epimorphism `e : A ⟶ I`, is
homotopy relative to `I` over `S` along `m`. -/
theorem isHomotopicRelOver_epi_comp_iff (p : X ⟶ S) (e : A ⟶ I) [Epi e] (m : I ⟶ B)
    (w : I ⟶ X) (v : B ⟶ S) (f g : B ⟶ X) :
    IsHomotopicRelOver p (e ≫ m) (e ≫ w) v f g ↔ IsHomotopicRelOver p m w v f g := by
  constructor
  · rintro ⟨F, h₀, h₁, hp, hi, hE⟩
    exact ⟨F, h₀, h₁, hp, (restriction_iff_of_epi e m w F).1 hi, hE⟩
  · rintro ⟨F, h₀, h₁, hp, hi, hE⟩
    exact ⟨F, h₀, h₁, hp, (restriction_iff_of_epi e m w F).2 hi, hE⟩

private theorem relativeFamilyEquiv_eq (i : A ⟶ B) (p : X ⟶ S) (u : A ⟶ X) (v : B ⟶ S)
    (h : u ≫ p = i ≫ v) {K : SSet.{u}} (k : K ⟶ relativeFiber i p u v h) :
    ((relativeFamilyEquiv i p u v h K) k).val =
      (B ◁ k) ≫ ((relativeFamilyEquiv i p u v h _) (𝟙 _)).val := by
  rw [← relativeFamilyEquiv_natural, Category.comp_id]

/-- The comparison map between the strict relative fibers for `m` and for `e ≫ m`. It is the
identity on families `B ⊗ K ⟶ X`. -/
private def relativeFiberEpiMap (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S) (w : I ⟶ X)
    (v : B ⟶ S) (h : w ≫ p = m ≫ v) (h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v) :
    relativeFiber m p w v h ⟶ relativeFiber (e ≫ m) p (e ≫ w) v h' :=
  (relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' _).symm
    ⟨((relativeFamilyEquiv m p w v h _) (𝟙 _)).val,
      (restriction_iff_of_epi e m w _).2 ((relativeFamilyEquiv m p w v h _) (𝟙 _)).property.1,
      ((relativeFamilyEquiv m p w v h _) (𝟙 _)).property.2⟩

private def relativeFiberEpiInv (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S) (w : I ⟶ X)
    (v : B ⟶ S) (h : w ≫ p = m ≫ v) (h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v) :
    relativeFiber (e ≫ m) p (e ≫ w) v h' ⟶ relativeFiber m p w v h :=
  (relativeFamilyEquiv m p w v h _).symm
    ⟨((relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' _) (𝟙 _)).val,
      (restriction_iff_of_epi e m w _).1
        ((relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' _) (𝟙 _)).property.1,
      ((relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' _) (𝟙 _)).property.2⟩

private theorem relativeFiberEpiMap_family (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S)
    (w : I ⟶ X) (v : B ⟶ S) (h : w ≫ p = m ≫ v) (h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v)
    {K : SSet.{u}} (k : K ⟶ relativeFiber m p w v h) :
    ((relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' K)
        (k ≫ relativeFiberEpiMap e m p w v h h')).val =
      ((relativeFamilyEquiv m p w v h K) k).val := by
  rw [relativeFamilyEquiv_natural, relativeFamilyEquiv_eq m p w v h k]
  congr 1
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem relativeFiberEpiInv_family (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S)
    (w : I ⟶ X) (v : B ⟶ S) (h : w ≫ p = m ≫ v) (h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v)
    {K : SSet.{u}} (k : K ⟶ relativeFiber (e ≫ m) p (e ≫ w) v h') :
    ((relativeFamilyEquiv m p w v h K) (k ≫ relativeFiberEpiInv e m p w v h h')).val =
      ((relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' K) k).val := by
  rw [relativeFamilyEquiv_natural, relativeFamilyEquiv_eq (e ≫ m) p (e ≫ w) v h' k]
  congr 1
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- **The strict relative fiber only depends on the image of `i`.** For an epimorphism
`e : A ⟶ I`, the strict fiber of the Leibniz cotensor of `m : I ⟶ B` over `(w, v)` is
isomorphic to that of `e ≫ m` over `(e ≫ w, v)`. Both represent the same families
`B ⊗ K ⟶ X`, because `e ▷ K` is an epimorphism (`restriction_iff_of_epi`). -/
def relativeFiberEpiIso (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S) (w : I ⟶ X)
    (v : B ⟶ S) (h : w ≫ p = m ≫ v) (h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v) :
    relativeFiber m p w v h ≅ relativeFiber (e ≫ m) p (e ≫ w) v h' where
  hom := relativeFiberEpiMap e m p w v h h'
  inv := relativeFiberEpiInv e m p w v h h'
  hom_inv_id := by
    apply (relativeFamilyEquiv m p w v h _).injective
    apply Subtype.ext
    rw [relativeFiberEpiInv_family, ← Category.id_comp (relativeFiberEpiMap e m p w v h h'),
      relativeFiberEpiMap_family]
  inv_hom_id := by
    apply (relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' _).injective
    apply Subtype.ext
    rw [relativeFiberEpiMap_family, ← Category.id_comp (relativeFiberEpiInv e m p w v h h'),
      relativeFiberEpiInv_family]

/-- The isomorphism `relativeFiberEpiIso` is the identity on families. -/
theorem relativeFiberEpiIso_hom_family (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S)
    (w : I ⟶ X) (v : B ⟶ S) (h : w ≫ p = m ≫ v) (h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v)
    {K : SSet.{u}} (k : K ⟶ relativeFiber m p w v h) :
    ((relativeFamilyEquiv (e ≫ m) p (e ≫ w) v h' K)
        (k ≫ (relativeFiberEpiIso e m p w v h h').hom)).val =
      ((relativeFamilyEquiv m p w v h K) k).val :=
  relativeFiberEpiMap_family e m p w v h h' k

/-- The isomorphism `relativeFiberEpiIso` sends the point of a filler to the point of the same
filler. -/
theorem relativePoint_comp_relativeFiberEpiIso_hom (e : A ⟶ I) [Epi e] (m : I ⟶ B)
    (p : X ⟶ S) (w : I ⟶ X) (v : B ⟶ S) (f : B ⟶ X) (hw : m ≫ f = w) (hv : f ≫ p = v) :
    relativePoint m p w v f hw hv ≫
        (relativeFiberEpiIso e m p w v (by rw [← hw, ← hv, Category.assoc])
          (by rw [← hw, ← hv, Category.assoc, Category.assoc, Category.assoc])).hom =
      relativePoint (e ≫ m) p (e ≫ w) v f (by rw [Category.assoc, hw]) hv := by
  apply (relativeFamilyEquiv (e ≫ m) p (e ≫ w) v _ _).injective
  apply Subtype.ext
  rw [relativeFiberEpiIso_hom_family, relativePoint_family, relativePoint_family]

/-- Isomorphism of the points of two fillers in the homotopy category of the strict relative
fiber does not change when `m` is precomposed with an epimorphism. -/
theorem relativeFiber_iso_epi_comp_iff (e : A ⟶ I) [Epi e] (m : I ⟶ B) (p : X ⟶ S)
    (w : I ⟶ X) (v : B ⟶ S) (f g : B ⟶ X)
    (hf : m ≫ f = w) (hf' : f ≫ p = v) (hg : m ≫ g = w) (hg' : g ≫ p = v) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv
          (relativePoint (e ≫ m) p (e ≫ w) v f (by rw [Category.assoc, hf]) hf')) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv
          (relativePoint (e ≫ m) p (e ≫ w) v g (by rw [Category.assoc, hg]) hg'))) ↔
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (relativePoint m p w v f hf hf')) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (relativePoint m p w v g hg hg'))) := by
  have h : w ≫ p = m ≫ v := by rw [← hf, ← hf', Category.assoc]
  have h' : (e ≫ w) ≫ p = (e ≫ m) ≫ v := by rw [Category.assoc, h, Category.assoc]
  let Φ := relativeFiberEpiIso e m p w v h h'
  have hΦf := relativePoint_comp_relativeFiberEpiIso_hom e m p w v f hf hf'
  have hΦg := relativePoint_comp_relativeFiberEpiIso_hom e m p w v g hg hg'
  have key (x : (Δ[0] : SSet.{u}) ⟶ relativeFiber m p w v h) :
      (mapHomotopyCategory Φ.hom).obj (HomotopyCategory.mk (SSet.yonedaEquiv x)) =
        HomotopyCategory.mk (SSet.yonedaEquiv (x ≫ Φ.hom)) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  have key' (x : (Δ[0] : SSet.{u}) ⟶ relativeFiber m p w v h) :
      (mapHomotopyCategory Φ.inv).obj (HomotopyCategory.mk (SSet.yonedaEquiv (x ≫ Φ.hom))) =
        HomotopyCategory.mk (SSet.yonedaEquiv x) := by
    have := SSet.yonedaEquiv_comp (x ≫ Φ.hom) Φ.inv
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
    rw [this]
    rfl
  constructor
  · rintro ⟨α⟩
    rw [← hΦf, ← hΦg] at α
    have β := (mapHomotopyCategory Φ.inv).mapIso α
    exact ⟨eqToIso (key' _).symm ≪≫ β ≪≫ eqToIso (key' _)⟩
  · rintro ⟨α⟩
    have β := (mapHomotopyCategory Φ.hom).mapIso α
    exact ⟨eqToIso (by rw [← hΦf, key]) ≪≫ β ≪≫ eqToIso (by rw [← hΦg, key])⟩

private theorem exists_epi_mono_factorization (i : A ⟶ B) :
    ∃ (I : SSet.{u}) (e : A ⟶ I) (m : I ⟶ B), Epi e ∧ Mono m ∧ e ≫ m = i :=
  ⟨_, Subcomplex.toRange i, (Subcomplex.range i).ι, inferInstance, inferInstance,
    Subcomplex.toRange_ι i⟩

/-- The fiber of the Leibniz cotensor of an arbitrary map `i` and an inner fibration is a
quasicategory. If it is nonempty the square has a filler, and the fiber is then isomorphic to
the fiber for the inclusion of the image of `i` (`relativeFiberEpiIso`). -/
theorem relativeFiber_quasicategory_of_hom (i : A ⟶ B) (p : X ⟶ S) [InnerFibration p]
    (u : A ⟶ X) (v : B ⟶ S) (h : u ≫ p = i ≫ v) : (relativeFiber i p u v h).Quasicategory := by
  constructor
  intro n j σ₀ h0 hn
  let x : (Λ[n + 2, j] : SSet.{u}) _⦋0⦌ :=
    (Λ[n + 2, j] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
      (horn.face j 0 (Ne.symm (ne_of_gt h0)))
  let G := (relativeFamilyEquiv i p u v h Δ[0]) (SSet.yonedaEquiv.symm x ≫ σ₀)
  let s : (Y : SSet.{u}) → (Y ⟶ Y ⊗ (Δ[0] : SSet.{u})) := fun Y ↦
    lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let f : B ⟶ X := s B ≫ G.val
  have hu : i ≫ f = u := by
    have hs : i ≫ s B = s A ≫ (i ▷ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s]
    dsimp only [f]
    rw [← Category.assoc, hs, Category.assoc, G.property.1]
    simp [s]
  have hv : f ≫ p = v := by
    dsimp only [f]
    rw [Category.assoc, G.property.2]
    simp [s]
  clear_value f
  clear G x s
  obtain ⟨I, e, m, _, _, rfl⟩ := exists_epi_mono_factorization i
  obtain rfl : e ≫ m ≫ f = u := by rw [← hu, Category.assoc]
  have hw : (m ≫ f) ≫ p = m ≫ v := by rw [Category.assoc, hv]
  have := relativeFiber_quasicategory m p (m ≫ f) v hw
  let Φ := relativeFiberEpiIso e m p (m ≫ f) v hw h
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ Φ.inv) h0 hn
  refine ⟨σ ≫ Φ.hom, ?_⟩
  exact (Iso.comp_inv_eq Φ).1 hσ |>.trans (Category.assoc _ _ _)

/-- **HTT §2.3.3, the paragraph before Definition 2.3.3.1 (April 9, 2017, printed p. 101), for
an arbitrary map `i`.** Let `p : X ⟶ S` be an inner fibration, `i : A ⟶ B` any map of
simplicial sets, and `f, g : B ⟶ X` two fillers of the square `u : A ⟶ X`, `v : B ⟶ S`. Then
`f` and `g` are homotopic relative to `A` over `S` in the sense of the cylinder description
(`IsHomotopicRelOver`) if and only if their points are isomorphic in the homotopy category of
`relativeFiber i p u v _`, which is a quasicategory by `relativeFiber_quasicategory_of_hom`.
The proof factors `i` through its image `A ↠ I ↪ B` and applies the monomorphism case
`isHomotopicRelOver_iff_relativeFiber_iso` to `I ↪ B`. -/
theorem isHomotopicRelOver_iff_relativeFiber_iso_of_hom (i : A ⟶ B) (p : X ⟶ S)
    [InnerFibration p] (u : A ⟶ X) (v : B ⟶ S) (f g : B ⟶ X)
    (hf : i ≫ f = u) (hf' : f ≫ p = v) (hg : i ≫ g = u) (hg' : g ≫ p = v) :
    IsHomotopicRelOver p i u v f g ↔
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (relativePoint i p u v f hf hf')) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (relativePoint i p u v g hg hg'))) := by
  obtain ⟨I, e, m, _, _, rfl⟩ := exists_epi_mono_factorization i
  obtain rfl : e ≫ m ≫ f = u := by rw [← hf, Category.assoc]
  have hmg : m ≫ g = m ≫ f := by
    rw [← cancel_epi e, ← Category.assoc, hg]
  exact (isHomotopicRelOver_epi_comp_iff p e m (m ≫ f) v f g).trans
    ((isHomotopicRelOver_iff_relativeFiber_iso m p (m ≫ f) v f g rfl hf' hmg hg').trans
      (relativeFiber_iso_epi_comp_iff e m p (m ≫ f) v f g rfl hf' hmg hg').symm)

/-- For an inner fibration and an arbitrary map `i`, homotopy relative to `A` over `S` is
symmetric. -/
theorem _root_.HigherToposTheory.IsHomotopicRelOver.symm_of_innerFibration_of_hom
    {p : X ⟶ S} [InnerFibration p] {i : A ⟶ B} {u : A ⟶ X} {v : B ⟶ S} {f g : B ⟶ X}
    (h : IsHomotopicRelOver p i u v f g) : IsHomotopicRelOver p i u v g f := by
  obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := h.fills
  obtain ⟨e⟩ := (isHomotopicRelOver_iff_relativeFiber_iso_of_hom i p u v f g hf hf' hg hg').1 h
  exact (isHomotopicRelOver_iff_relativeFiber_iso_of_hom i p u v g f hg hg' hf hf').2 ⟨e.symm⟩

/-- For an inner fibration and an arbitrary map `i`, homotopy relative to `A` over `S` is
transitive. -/
theorem _root_.HigherToposTheory.IsHomotopicRelOver.trans_of_innerFibration_of_hom
    {p : X ⟶ S} [InnerFibration p] {i : A ⟶ B} {u : A ⟶ X} {v : B ⟶ S} {f g k : B ⟶ X}
    (h₁ : IsHomotopicRelOver p i u v f g) (h₂ : IsHomotopicRelOver p i u v g k) :
    IsHomotopicRelOver p i u v f k := by
  obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := h₁.fills
  obtain ⟨-, hk, hk'⟩ := h₂.fills
  obtain ⟨e₁⟩ :=
    (isHomotopicRelOver_iff_relativeFiber_iso_of_hom i p u v f g hf hf' hg hg').1 h₁
  obtain ⟨e₂⟩ :=
    (isHomotopicRelOver_iff_relativeFiber_iso_of_hom i p u v g k hg hg' hk hk').1 h₂
  exact (isHomotopicRelOver_iff_relativeFiber_iso_of_hom i p u v f k hf hf' hk hk').2
    ⟨e₁ ≪≫ e₂⟩

/-- For an inner fibration `p` and an arbitrary map `i`, homotopy relative to `A` over `S` is
an equivalence relation on the fillers of a square `u : A ⟶ X`, `v : B ⟶ S`. -/
theorem isHomotopicRelOver_equivalence_of_hom (p : X ⟶ S) [InnerFibration p] (i : A ⟶ B)
    (u : A ⟶ X) (v : B ⟶ S) :
    Equivalence fun f g : {f : B ⟶ X // i ≫ f = u ∧ f ≫ p = v} ↦
      IsHomotopicRelOver p i u v f.val g.val where
  refl f := by
    obtain ⟨f, rfl, rfl⟩ := f
    exact IsHomotopicRelOver.refl p i f
  symm h := h.symm_of_innerFibration_of_hom
  trans h₁ h₂ := h₁.trans_of_innerFibration_of_hom h₂

end Image

end

end HigherToposTheory.RelativeHomotopyFiber
