module

public import HigherToposTheory.Chapter7.ProductWedgeComparison

import all HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Reduction of HTT Lemma 7.3.3.5 to the boundary restriction

In the proof of [HTT Lemma 7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783)
(printed p. 765) the comparison functor `[C × D, X] → [C, X] × [D, X]` is factored as
`[C × D, X] → Fun(K, X)' → Fun(W, X)' → [C, X] × [D, X]`, where
`K = (C₀ × D) ∪ (C × D₀)` is the boundary of HTT Lemma 7.3.3.4 and
`W = ({1_C} × D) ∪ (C × {1_D})` is the wedge. Primes mark the left-exactness conditions on the
pieces.

* `boundaryLeftExactFunctors c₀ d₀ X = Fun(K, X)'` consists of the functors `G : K → X`
  whose restrictions to `C₀ × D` and `C × D₀` are left exact
  (`mem_boundaryLeftExactFunctors_iff`). The key input is
  `isLeftExact_iff_comp_productSliceLeft`: for a contractible `E` with finite limits, a functor
  `C × E → X` is left exact iff its restriction to `C × {e}` is.
* `trivialKanFibrations_boundaryToWedgeRestriction`: restriction `Fun(K, X)' → Fun(W, X)'` is a
  trivial Kan fibration.
* `categoricalEquivalences_productLeftExactRestriction_iff_boundary`: the comparison functor is
  a categorical equivalence iff restriction `[C × D, X] → Fun(K, X)'` is one. That last map is
  the map `φ` of the printed proof. `ProductLeftExactInverse` proves that `φ` is a categorical
  equivalence (`categoricalEquivalences_productBoundaryRestriction`), by way of an explicit
  inverse of the comparison functor. The printed appeal to Proposition 4.3.2.15 is not used:
  `K` is not a full subcategory of `C × D`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Generalities -/

theorem range_preimage_ι_comp_le {A B : SSet.{u}} (f : A ⟶ B) (L : B.Subcomplex) :
    Subcomplex.range ((L.preimage f).ι ≫ f) ≤ L := by
  rintro n _ ⟨x, rfl⟩
  exact x.2

/-- The preimage of a subcomplex is a pullback. -/
theorem isPullback_preimage_lift {A B : SSet.{u}} (f : A ⟶ B) (L : B.Subcomplex) :
    IsPullback (L.preimage f).ι (Subcomplex.lift ((L.preimage f).ι ≫ f) (range_preimage_ι_comp_le f L))
      f L.ι := by
  have hcomm : (L.preimage f).ι ≫ f =
      Subcomplex.lift ((L.preimage f).ι ≫ f) (range_preimage_ι_comp_le f L) ≫ L.ι :=
    (Subcomplex.lift_ι _ _).symm
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) fun s ↦ ?_)
  let l : s.pt ⟶ (L.preimage f : SSet.{u}) := Subcomplex.lift s.fst (by
    rintro n _ ⟨z, rfl⟩
    change f.app n (s.fst.app n z) ∈ L.obj n
    rw [← NatTrans.comp_app_apply, s.condition]
    exact (s.snd.app n z).2)
  have hl : l ≫ (L.preimage f).ι = s.fst := Subcomplex.lift_ι _ _
  refine ⟨l, hl, ?_, fun {m} hm _ ↦ ?_⟩
  · apply (cancel_mono L.ι).1
    change (l ≫ Subcomplex.lift ((L.preimage f).ι ≫ f) (range_preimage_ι_comp_le f L)) ≫ L.ι = _
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hl, s.condition]
  · apply (cancel_mono (L.preimage f).ι).1
    simp only [PullbackCone.mk_fst] at hm
    rw [hm, hl]

/-- In a contractible simplicial set every vertex is final. -/
theorem isFinal_of_trivialKanFibrations {E : SSet.{u}} (h : trivialKanFibrations (terminal.from E))
    (e : E _⦋0⦌) : IsFinal E e := by
  intro n f _
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have hl := h (∂Δ[n + 1]).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq f (∂Δ[n + 1]).ι (terminal.from E) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem quasicategory_tensor'' (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory :=
  SSet.quasicategory_of_innerFibration (snd A B)

private theorem trivialKanFibrations_fst {C E : SSet.{u}}
    (hE : trivialKanFibrations (terminal.from E)) : trivialKanFibrations (fst C E) :=
  trivialKanFibrations.of_isPullback
    (IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct C E)
      terminalIsTerminal).flip hE

private theorem trivialKanFibrations_snd {E D : SSet.{u}}
    (hE : trivialKanFibrations (terminal.from E)) : trivialKanFibrations (snd E D) :=
  trivialKanFibrations.of_isPullback
    (IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct E D)
      terminalIsTerminal) hE

/-- **Left exactness on `C × E` for contractible `E`.** If `C` admits finite limits and `E` is
a contractible ∞-category admitting finite limits, a functor `H : C × E → X` is left exact iff
its restriction to `C × {e}` is. -/
theorem isLeftExact_iff_comp_productSliceLeft {C E X : SSet.{u}} [C.Quasicategory]
    [E.Quasicategory] [X.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (hE : AdmitsFiniteColimits E.op) (hEc : trivialKanFibrations (terminal.from E)) (e : E _⦋0⦌)
    (H : C ⊗ E ⟶ X) : IsLeftExact H ↔ IsLeftExact (productSliceLeft C e ≫ H) := by
  let := quasicategory_tensor'' C E
  have hCE := admitsFiniteColimits_op_prod hC hE
  refine ⟨fun hH ↦ IsKappaLeftExact.comp
    (isLeftExact_productSliceLeft hC (isFinal_of_trivialKanFibrations hEc e)) hH, fun h ↦ ?_⟩
  have hfst : IsLeftExact (fst C E) := by
    rw [isLeftExact_iff_preservesFiniteLimitDiagrams hCE]
    intro K _ q hq
    exact ((isLimitDiagram_prod_iff q).1 hq).1
  have hcomp : IsLeftExact (fst C E ≫ productSliceLeft C e ≫ H) := IsKappaLeftExact.comp hfst h
  have hhtpy : AreHomotopic (fst C E ≫ productSliceLeft C e) (𝟙 _) :=
    areHomotopic_of_comp_trivialKanFibration (trivialKanFibrations_fst hEc) (by
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp])
  refine isLeftExact_of_areHomotopic_of_finiteLimits hCE ?_ hcomp
  have := hhtpy.comp_right H
  rwa [Category.assoc, Category.id_comp] at this

/-- **Left exactness on `E × D` for contractible `E`.** The mirror image of
`isLeftExact_iff_comp_productSliceLeft`. -/
theorem isLeftExact_iff_comp_productSliceRight {E D X : SSet.{u}} [E.Quasicategory]
    [D.Quasicategory] [X.Quasicategory] (hE : AdmitsFiniteColimits E.op)
    (hD : AdmitsFiniteColimits D.op) (hEc : trivialKanFibrations (terminal.from E)) (e : E _⦋0⦌)
    (H : E ⊗ D ⟶ X) : IsLeftExact H ↔ IsLeftExact (productSliceRight e D ≫ H) := by
  let := quasicategory_tensor'' E D
  have hED := admitsFiniteColimits_op_prod hE hD
  refine ⟨fun hH ↦ IsKappaLeftExact.comp
    (isLeftExact_productSliceRight hD (isFinal_of_trivialKanFibrations hEc e)) hH, fun h ↦ ?_⟩
  have hsnd : IsLeftExact (snd E D) := by
    rw [isLeftExact_iff_preservesFiniteLimitDiagrams hED]
    intro K _ q hq
    exact ((isLimitDiagram_prod_iff q).1 hq).2
  have hcomp : IsLeftExact (snd E D ≫ productSliceRight e D ≫ H) := IsKappaLeftExact.comp hsnd h
  have hhtpy : AreHomotopic (snd E D ≫ productSliceRight e D) (𝟙 _) :=
    areHomotopic_of_comp_trivialKanFibration (trivialKanFibrations_snd hEc) (by
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp])
  refine isLeftExact_of_areHomotopic_of_finiteLimits hED ?_ hcomp
  have := hhtpy.comp_right H
  rwa [Category.assoc, Category.id_comp] at this

/-! ### Functors on the boundary -/

variable {C D : SSet.{u}} {c₀ : C _⦋0⦌} {d₀ : D _⦋0⦌} (hc₀ : IsFinal C c₀) (hd₀ : IsFinal D d₀)
  (X : SSet.{u})

/-- The inclusion `W ⊆ K` of the wedge into the boundary. -/
abbrev wedgeToBoundary : (productWedge c₀ d₀ : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
  Subcomplex.homOfLE (productWedge_le_productFinalBoundary hc₀ hd₀)

/-- `Fun(K, X)'`: functors on the boundary `K = (C₀ × D) ∪ (C × D₀)` whose restriction to the
wedge lies in `Fun(W, X)'`. By `mem_boundaryLeftExactFunctors_iff` these are the functors whose
restrictions to `C₀ × D` and `C × D₀` are left exact. -/
abbrev boundaryLeftExactFunctors :
    (functorSimplicialSet (productFinalBoundary C D : SSet.{u}) X).Subcomplex :=
  (wedgeLeftExactFunctors c₀ d₀ X).preimage (preF (wedgeToBoundary hc₀ hd₀) X)

/-- Restriction `Fun(K, X)' → Fun(W, X)'`. -/
abbrev boundaryToWedgeRestriction :
    (boundaryLeftExactFunctors hc₀ hd₀ X : SSet.{u}) ⟶ (wedgeLeftExactFunctors c₀ d₀ X : SSet.{u}) :=
  Subcomplex.lift ((boundaryLeftExactFunctors hc₀ hd₀ X).ι ≫ preF (wedgeToBoundary hc₀ hd₀) X)
    (by rintro n _ ⟨x, rfl⟩; exact x.2)

/-- **Restriction from the boundary to the wedge** is a trivial Kan fibration
`Fun(K, X)' → Fun(W, X)'`. -/
theorem trivialKanFibrations_boundaryToWedgeRestriction [X.Quasicategory] :
    trivialKanFibrations (boundaryToWedgeRestriction hc₀ hd₀ X) :=
  trivialKanFibrations.of_isPullback
    (isPullback_preimage_lift (preF (wedgeToBoundary hc₀ hd₀) X) (wedgeLeftExactFunctors c₀ d₀ X))
    (trivialKanFibrations_pre_productWedge_le_productFinalBoundary hc₀ hd₀ X)

/-- The inclusion `C₀ × D ⊆ K`. -/
abbrev finalLeftToBoundary (C D : SSet.{u}) :
    (finalObjectsSubcategory C : SSet.{u}) ⊗ D ⟶ (productFinalBoundary C D : SSet.{u}) :=
  (productFinalBoundary C D).lift ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D) le_sup_left

/-- The inclusion `C × D₀ ⊆ K`. -/
abbrev finalRightToBoundary (C D : SSet.{u}) :
    C ⊗ (finalObjectsSubcategory D : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
  (productFinalBoundary C D).lift (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι) le_sup_right

theorem wedgeInl_comp_wedgeToBoundary :
    wedgeInl c₀ d₀ ≫ wedgeToBoundary hc₀ hd₀ =
      productSliceLeft C (⟨d₀, mem_finalObjectsSubcategory hd₀⟩ :
        (finalObjectsSubcategory D : SSet.{u}) _⦋0⦌) ≫ finalRightToBoundary C D := by
  apply (cancel_mono (productFinalBoundary C D).ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc,
      SSet.const_comp]
    rfl

theorem wedgeInr_comp_wedgeToBoundary :
    wedgeInr c₀ d₀ ≫ wedgeToBoundary hc₀ hd₀ =
      productSliceRight (⟨c₀, mem_finalObjectsSubcategory hc₀⟩ :
        (finalObjectsSubcategory C : SSet.{u}) _⦋0⦌) D ≫ finalLeftToBoundary C D := by
  apply (cancel_mono (productFinalBoundary C D).ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc,
      SSet.const_comp]
    rfl
  · simp

/-- **Left exactness bookkeeping for the boundary.** For `C`, `D` and `X` with finite limits, a
functor `G : K → X` lies in `Fun(K, X)'` iff its restrictions to `C₀ × D` and `C × D₀` are left
exact (the restriction conditions in HTT Lemma 7.3.3.4(3)). -/
theorem mem_boundaryLeftExactFunctors_iff [C.Quasicategory] [D.Quasicategory] [X.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    (G : (functorSimplicialSet (productFinalBoundary C D : SSet.{u}) X) _⦋0⦌) :
    G ∈ (boundaryLeftExactFunctors hc₀ hd₀ X).obj (op ⦋0⦌) ↔
      IsLeftExact (finalLeftToBoundary C D ≫ functorSimplicialSetVertexEquiv _ X G) ∧
        IsLeftExact (finalRightToBoundary C D ≫ functorSimplicialSetVertexEquiv _ X G) := by
  have hC₀ := admitsFiniteColimits_op_finalObjectsSubcategory ⟨c₀, hc₀⟩
  have hD₀ := admitsFiniteColimits_op_finalObjectsSubcategory ⟨d₀, hd₀⟩
  have tC := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨SSet.HomotopyCategory.mk c₀, (stronglyFinal_iff_isFinal _).2 hc₀⟩)
  have tD := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨SSet.HomotopyCategory.mk d₀, (stronglyFinal_iff_isFinal _).2 hd₀⟩)
  let : (finalObjectsSubcategory C : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (finalObjectsSubcategory D : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  change (preF (wedgeToBoundary hc₀ hd₀) X).app (op ⦋0⦌) G ∈
    (wedgeLeftExactFunctors c₀ d₀ X).obj (op ⦋0⦌) ↔ _
  rw [mem_wedgeLeftExactFunctors_iff, functorSimplicialSetVertexEquiv_preF, ← Category.assoc,
    ← Category.assoc, wedgeInl_comp_wedgeToBoundary, wedgeInr_comp_wedgeToBoundary,
    Category.assoc, Category.assoc,
    ← isLeftExact_iff_comp_productSliceLeft hC hD₀ tD.2,
    ← isLeftExact_iff_comp_productSliceRight hC₀ hD tC.2, and_comm]

/-! ### The reduction -/

theorem range_leftExactFunctors_preF_productFinalBoundary_le [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) :
    Subcomplex.range ((leftExactFunctors (C ⊗ D) X).ι ≫ preF (productFinalBoundary C D).ι X) ≤
      boundaryLeftExactFunctors hc₀ hd₀ X := by
  rintro n _ ⟨F, rfl⟩
  have h := range_leftExactFunctors_preF_productWedge_le c₀ d₀ X hC hD hc₀ hd₀ n ⟨F, rfl⟩
  change (preF (wedgeToBoundary hc₀ hd₀) X).app n
    ((preF (productFinalBoundary C D).ι X).app n F.1) ∈ (wedgeLeftExactFunctors c₀ d₀ X).obj n
  rw [← NatTrans.comp_app_apply, preF_comp, Subcomplex.homOfLE_ι]
  exact h

/-- The map `φ : [C × D, X] → Fun(K, X)'` of the printed proof: restriction to the boundary. -/
abbrev productBoundaryRestriction [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) :
    (leftExactFunctors (C ⊗ D) X : SSet.{u}) ⟶ (boundaryLeftExactFunctors hc₀ hd₀ X : SSet.{u}) :=
  Subcomplex.lift _ (range_leftExactFunctors_preF_productFinalBoundary_le hc₀ hd₀ X hC hD)

theorem productBoundaryRestriction_comp_boundaryToWedgeRestriction [C.Quasicategory]
    [D.Quasicategory] (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) :
    productBoundaryRestriction hc₀ hd₀ X hC hD ≫ boundaryToWedgeRestriction hc₀ hd₀ X =
      productWedgeRestriction c₀ d₀ X hC hD hc₀ hd₀ := by
  apply (cancel_mono (wedgeLeftExactFunctors c₀ d₀ X).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
    preF_comp, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]

/-- **Reduction of HTT Lemma 7.3.3.5 to the boundary restriction.** For `C` and `D` admitting
finite limits with final objects `c₀`, `d₀`, and `X` an ∞-category with a final object, the
comparison functor `[C × D, X] → [C, X] × [D, X]` is a categorical equivalence iff the
restriction `φ : [C × D, X] → Fun(K, X)'` to the boundary `K = (C₀ × D) ∪ (C × D₀)` is one. -/
theorem categoricalEquivalences_productLeftExactRestriction_iff_boundary [C.Quasicategory]
    [D.Quasicategory] (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    [X.Quasicategory] (hX : ∃ x : X _⦋0⦌, IsFinal X x) :
    categoricalEquivalences (productLeftExactRestriction hC hD hc₀ hd₀ X) ↔
      categoricalEquivalences (productBoundaryRestriction hc₀ hd₀ X hC hD) := by
  rw [categoricalEquivalences_productLeftExactRestriction_iff c₀ d₀ X hC hD hc₀ hd₀ hX,
    ← productBoundaryRestriction_comp_boundaryToWedgeRestriction hc₀ hd₀ X hC hD]
  have h : categoricalEquivalences (boundaryToWedgeRestriction hc₀ hd₀ X) := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_boundaryToWedgeRestriction hc₀ hd₀ X
  exact ⟨fun h' ↦ categoricalEquivalences.of_postcomp _ _ h h',
    fun h' ↦ categoricalEquivalences.comp_mem _ _ h' h⟩

end

end HigherToposTheory
