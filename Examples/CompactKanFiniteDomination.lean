module

public import HigherToposTheory.Chapter5.CompactKanFiniteDomination
public import HigherToposTheory.Chapter5.FiniteKanComplexLoops
public import HigherToposTheory.Chapter1.DiscreteSpaces
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Concrete witnesses for actual simplicial finite domination

Non-trivial moving examples demonstrating `CompactKanFiniteDomination`:

1. A prescribed non-equivalence split epimorphism `r₀ : simplicialLoopCircle ⨿ Δ[0] ⟶ circleKan`
   onto the non-contractible compact Kan circle extends literally along an anodyne Kan replacement
   `j : K ⟶ K_f` to an actual simplicial retraction `r : K_f ⟶ circleKan` with an actual simplicial
   homotopy section `i : circleKan ⟶ K_f`, while `K_f` cannot be finite.
2. A non-injective split epimorphism `r₀ : discreteKan (Fin 3) ⟶ discreteKan Bool` (strictly not
   an isomorphism in `KanHomotopyCategory`) admits an actual anodyne Kan replacement factorization
   with a simplicial homotopy section.
3. Applying the compact Kan specialization to `circleKan` produces a finite subcomplex `Y` of
   `circleKan` and an actual simplicial finite domination factoring `Y.ι` through an anodyne Kan
   replacement `K_f`, with `¬ K_f.Finite`.
4. Negative witness: the infinite discrete Kan complex `discreteKan ℤ` admits no
   `SimplicialFiniteDomination`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactKanFiniteDomination

public section

noncomputable section

private theorem finite_discreteKan_example (A : Type) [Finite A] :
    SSet.Finite (discreteKan A).obj := by
  have : (discreteKan A).obj.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine Set.eq_univ_of_forall fun a ↦ ?_
    exact (discreteKan A).obj.σ_mem_degenerate (0 : Fin (n + 1)) a⟩
  refine finite_of_hasDimensionLT _ 1 fun n _ ↦ ?_
  have : Finite ((discreteKan A).obj _⦋n⦌) := inferInstanceAs (Finite A)
  exact Subtype.finite

/-- Witness 1 (Step 1 on a non-contractible Kan target with a non-equivalence prescribed map):
adding a disjoint point to `simplicialLoopCircle` yields a finite simplicial set `K` and a
prescribed split epimorphism `r₀ : K ⟶ circleKan.obj` in `KanHomotopyCategory` that extends
literally through an anodyne Kan replacement `j : K ⟶ K_f` to an actual simplicial domination of
`circleKan.obj`, and `K_f` is necessarily non-finite. -/
theorem circle_coprod_anodyne_domination_witness :
    let K : SSet.{0} := simplicialLoopCircle.{0} ⨿ (Δ[0] : SSet.{0})
    K.Finite ∧
      ∃ (r₀ : K ⟶ circleKan.{0}.obj),
        IsSplitEpi (toKanHomotopyCategory.map r₀) ∧
        ∃ (K_f : SSet.{0}) (_ : K_f.KanComplex) (j : K ⟶ K_f)
          (r : K_f ⟶ circleKan.{0}.obj) (i : circleKan.{0}.obj ⟶ K_f),
          SSet.anodyneExtensions j ∧ j ≫ r = r₀ ∧
            Nonempty (SSet.Homotopy (i ≫ r) (𝟙 circleKan.{0}.obj)) ∧ ¬ K_f.Finite := by
  intro K
  have hK : K.Finite := inferInstance
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  obtain ⟨f, hf⟩ := exists_geometricWeakEquivalence_circleKan.{0}
  have hfIso : IsIso (toKanHomotopyCategory.map f) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
  let π : (Δ[1] : SSet.{0}) ⟶ simplicialLoopCircle.{0} :=
    coequalizer.π (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ 1)
  let x₀ : circleKan.{0}.obj _⦋0⦌ :=
    f.app (op ⦋0⦌) (π.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  let r₀ : K ⟶ circleKan.{0}.obj := coprod.desc f (SSet.const x₀)
  have hSplit : IsSplitEpi (toKanHomotopyCategory.map r₀) := by
    refine ⟨⟨inv (toKanHomotopyCategory.map f) ≫ toKanHomotopyCategory.map coprod.inl, ?_⟩⟩
    rw [Category.assoc, ← Functor.map_comp]
    change inv (toKanHomotopyCategory.map f) ≫
      toKanHomotopyCategory.map (coprod.inl ≫ coprod.desc f (SSet.const x₀)) = _
    rw [coprod.inl_desc, IsIso.inv_hom_id]
  obtain ⟨K_f, hKf, j, r, i, hj, hr, hH⟩ := exists_anodyne_kan_domination_of_isSplitEpi r₀ hSplit
  refine ⟨hK, r₀, hSplit, K_f, hKf, j, r, i, hj, hr, hH, fun hFin ↦ ?_⟩
  obtain ⟨ret⟩ := (nonempty_retract_toKanHomotopyCategory_iff circleKan.{0}.obj K_f).2 ⟨i, r, hH⟩
  exact (isEmpty_retract_circleKan_of_finite_kanComplex K_f).false ret

/-- Witness 2 (Step 1 with a strictly non-isomorphic prescribed split epimorphism):
collapsing `Fin 3` onto `Bool` defines a map of finite discrete Kan complexes that is a split
epimorphism in `KanHomotopyCategory`, is NOT an isomorphism there, and factors literally through an
anodyne Kan replacement with an actual simplicial homotopy section. -/
theorem discrete_nonIso_anodyne_domination_witness :
    let q : Fin 3 → Bool := fun k ↦ decide (k ≠ 0)
    let r₀ : (discreteKan (Fin 3)).obj ⟶ (discreteKan Bool).obj :=
      (discreteKanFunctor.map (TypeCat.ofHom q)).hom
    SSet.Finite (discreteKan (Fin 3)).obj ∧
      IsSplitEpi (toKanHomotopyCategory.map r₀) ∧
      ¬ IsIso (toKanHomotopyCategory.map r₀) ∧
      ∃ (K_f : SSet.{0}) (_ : K_f.KanComplex)
        (j : (discreteKan (Fin 3)).obj ⟶ K_f)
        (r : K_f ⟶ (discreteKan Bool).obj)
        (i : (discreteKan Bool).obj ⟶ K_f),
        SSet.anodyneExtensions j ∧ j ≫ r = r₀ ∧
          Nonempty (SSet.Homotopy (i ≫ r) (𝟙 (discreteKan Bool).obj)) := by
  intro q r₀
  let : (discreteKan Bool).obj.KanComplex := (discreteKan Bool).property
  have hFin : SSet.Finite (discreteKan (Fin 3)).obj := finite_discreteKan_example (Fin 3)
  let s : Bool → Fin 3 := fun b ↦ if b then 1 else 0
  let s₀ : (discreteKan Bool).obj ⟶ (discreteKan (Fin 3)).obj :=
    (discreteKanFunctor.map (TypeCat.ofHom s)).hom
  have hs : s₀ ≫ r₀ = 𝟙 (discreteKan Bool).obj := by
    ext n b
    cases b <;> rfl
  have hSplit : IsSplitEpi (toKanHomotopyCategory.map r₀) := by
    refine ⟨⟨toKanHomotopyCategory.map s₀, ?_⟩⟩
    rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
  have hNotIso : ¬ IsIso (toKanHomotopyCategory.map r₀) := by
    intro hIso
    have hGeom : simplicialGeometricWeakEquivalences r₀ :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map r₀).2 hIso
    have hπ₀ : IsIso (π₀Functor.map r₀) :=
      simplicialGeometricWeakEquivalences_invertedBy_components r₀ hGeom
    have hInj : Function.Injective (mapπ₀ r₀) :=
      (mono_iff_injective (π₀Functor.map r₀)).1 inferInstance
    have h12 : mapπ₀ r₀ (π₀.mk (1 : Fin 3)) = mapπ₀ r₀ (π₀.mk (2 : Fin 3)) := rfl
    have hEq := hInj h12
    have hVal : (1 : Fin 3) = (2 : Fin 3) :=
      (π₀DiscreteKanEquiv_mk (A := Fin 3) 1).symm.trans
        ((congrArg (π₀DiscreteKanEquiv (Fin 3)) hEq).trans (π₀DiscreteKanEquiv_mk (A := Fin 3) 2))
    exact absurd hVal (by decide)
  obtain ⟨K_f, hKf, j, r, i, hj, hr, hH⟩ := exists_anodyne_kan_domination_of_isSplitEpi r₀ hSplit
  exact ⟨hFin, hSplit, hNotIso, K_f, hKf, j, r, i, hj, hr, hH⟩

/-- Witness 3 (Step 2 on the compact non-contractible Kan circle):
`circleKan` admits a finite subcomplex `Y` and an actual simplicial finite domination factoring
`Y.ι` through an anodyne Kan replacement `K_f`, and the Kan replacement `K_f` is necessarily
non-finite. -/
theorem circle_subcomplex_finite_domination_witness :
    ∃ (Y : circleKan.{0}.obj.Subcomplex) (_ : SSet.Finite (Y : SSet.{0}))
      (K_f : SSet.{0}) (_ : K_f.KanComplex)
      (j : (Y : SSet.{0}) ⟶ K_f) (r : K_f ⟶ circleKan.{0}.obj) (i : circleKan.{0}.obj ⟶ K_f),
      SSet.anodyneExtensions j ∧ j ≫ r = Y.ι ∧
        Nonempty (SSet.Homotopy (i ≫ r) (𝟙 circleKan.{0}.obj)) ∧ ¬ K_f.Finite := by
  let : circleKan.{0}.obj.KanComplex := circleKan.{0}.property
  obtain ⟨Y, hY, K_f, hKf, j, r, i, hj, hr, hH⟩ :=
    exists_finite_subcomplex_anodyne_domination_of_isCompactObject circleKan.{0}
      isCompactObject_circleKan
  refine ⟨Y, hY, K_f, hKf, j, r, i, hj, hr, hH, fun hFin ↦ ?_⟩
  obtain ⟨ret⟩ := (nonempty_retract_toKanHomotopyCategory_iff circleKan.{0}.obj K_f).2 ⟨i, r, hH⟩
  exact (isEmpty_retract_circleKan_of_finite_kanComplex K_f).false ret

/-- Witness 4 (Negative witness): the infinite discrete Kan complex `discreteKan ℤ` admits no
actual simplicial finite domination. -/
theorem discreteInt_no_simplicialFiniteDomination_witness :
    IsEmpty (SimplicialFiniteDomination (discreteKan ℤ).obj) := by
  refine ⟨fun D ↦ ?_⟩
  have hCompact : IsCompactObject.{1, 0} (spaces.ofKan (discreteKan ℤ)) :=
    (isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination (discreteKan ℤ)).2 ⟨D⟩
  have hFinπ₀ : Finite (π₀ (discreteKan ℤ).obj) :=
    finite_π₀_of_isCompactObject_spaces (discreteKan ℤ) hCompact
  have hFinZ : Finite ℤ := Finite.of_equiv _ (π₀DiscreteKanEquiv ℤ)
  exact not_finite_iff_infinite.2 inferInstance hFinZ

end

end

end HigherToposTheory.Examples.CompactKanFiniteDomination
