import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter3.SharpMappingCoherentExtensions
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
# Examples and Negative Controls for HTT Corollary 4.4.4.10

Concrete witnesses and genuine negative controls for `HigherToposTheory.Chapter4.WeaklyContractibleColimits`:

1. **Positive witness 1 (non-constant equivalence diagram in a Kan complex):**
   `𝟙 SSet.coherentIso : SSet.coherentIso ⟶ SSet.coherentIso` is a non-constant diagram over the
   weakly contractible simplicial set `SSet.coherentIso` carrying every edge to an equivalence;
   it admits both a colimit diagram and a limit diagram.
   The edge on `Δ[1]` below also checks distinct endpoints and both cone restrictions.
2. **Positive witness 2 (constant diagram over `Idem` in the non-Kan ∞-category `nerve (Fin 2)`):**
   the constant diagram `SSet.const (ComposableArrows.mk₀ (0 : Fin 2)) : Idem ⟶ nerve (Fin 2)`
   carries every edge to an equivalence, and its constant right/left cones are colimit/limit
   cones in `nerve (Fin 2)`.
3. **Negative control 1 (cone edges must be equivalences in Corollary 4.4.4.10(2)):**
   in `nerve (Fin 2)`, the extension `pBar : Δ[1] ⋆ Δ[0] ⟶ nerve (Fin 2)` restricting to the
   constant diagram at `0` on `Δ[1]` and sending the cone point to `1` sends the mixed edges to
   the non-equivalence `0 ⟶ 1`, and is **not** a colimit diagram (`¬ IsColimitDiagram pBar`).
   Dually, the left cone `qBar : Δ[0] ⋆ Δ[1] ⟶ nerve (Fin 2)` sending the cone point to `0` and
   `Δ[1]` constantly to `1` is **not** a limit cone (`¬ IsLimitCone`).
4. **Negative control 2 (weak contractibility of `K` is essential):**
   for the empty simplicial set `K = (⊥ : SSet.Subcomplex Δ[0]).toSSet` (which is not weakly
   contractible), the constant right cone `K ⋆ Δ[0] ⟶ nerve (Fin 2)` at `1` carries every edge of
   `K ⋆ Δ[0]` to an equivalence (every edge is degenerate at `1`), yet is **not** a colimit
   diagram because `1` is not initial in `Fin 2`.
-/

open CategoryTheory Opposite
open scoped Simplicial

namespace WeaklyContractibleColimitsExamples

/-! ### Helper lemmas for concrete witnesses -/

private def fin2Vertex (i : Fin 2) : (nerve (Fin 2)) _⦋0⦌ :=
  ComposableArrows.mk₀ i

private def fin2Edge01 : (nerve (Fin 2)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Nat.zero_le 1) : (0 : Fin 2) ⟶ 1)

private lemma isWeaklyContractible_deltaOne :
    HigherToposTheory.IsWeaklyContractible (Δ[1] : SSet.{0}) :=
  HigherToposTheory.isWeaklyContractible_stdSimplex _

private lemma isIso_homMk_of_kanComplex {Z : SSet.{0}} [Z.KanComplex] (e : Z _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  obtain ⟨g, hg⟩ := (HigherToposTheory.bijective_comp_equivalenceCore_ι Z Z).2 (𝟙 Z)
  have hmem : e ∈ (SSet.equivalenceCore Z).obj (op ⦋1⦌) := by
    have h1 := congrArg (fun f ↦ f.app (op ⦋1⦌) e) hg
    change (g.app (op ⦋1⦌) e).1 = e at h1
    rw [← h1]
    exact (g.app (op ⦋1⦌) e).2
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' e)).mp hmem

private lemma isIso_homMk_const_edge {K C : SSet.{0}} [C.Quasicategory] (x : C _⦋0⦌)
    (e : K _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' ((SSet.const x : K ⟶ C).app (op ⦋1⦌) e))) := by
  have heq : (SSet.const x : K ⟶ C).app (op ⦋1⦌) e = (SSet.Edge.id x).edge := by
    have hconst : (SSet.const x : K ⟶ C).app (op ⦋1⦌) e =
        C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := rfl
    have hσ : (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
      ext i; fin_cases i <;> rfl
    rw [hconst, ← hσ]
    rfl
  have hmem : (SSet.Edge.id x).edge ∈ (SSet.equivalenceCore C).obj (op ⦋1⦌) :=
    (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
      (SSet.Edge.id x)).mpr (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  rw [heq]
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' (SSet.Edge.id x).edge)).mp hmem

private lemma not_isIso_homMk_fin2_01 :
    ¬ IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' fin2Edge01)) := by
  intro hIso
  let F : (nerve (Fin 2)).HomotopyCategory ⥤ Fin 2 :=
    SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve (Fin 2))))
  have hFunc : IsIso (F.map (SSet.HomotopyCategory.homMk (SSet.Edge.mk' fin2Edge01))) :=
    F.map_isIso _
  let g := inv (F.map (SSet.HomotopyCategory.homMk (SSet.Edge.mk' fin2Edge01)))
  have hle : (1 : Fin 2) ≤ 0 := g.down.down
  exact absurd hle (by decide)

/-! ### Positive witness 1: Non-constant equivalence diagram `𝟙 SSet.coherentIso` -/

example :
    ∃ pBar : HigherToposTheory.simplicialJoin SSet.coherentIso.{0} (Δ[0] : SSet.{0}) ⟶
        SSet.coherentIso.{0},
      HigherToposTheory.simplicialJoinInl SSet.coherentIso.{0} Δ[0] ≫ pBar = 𝟙 _ ∧
        HigherToposTheory.IsColimitDiagram pBar := by
  have : SSet.coherentIso.{0}.KanComplex := HigherToposTheory.coherentIso_kanComplex
  exact HigherToposTheory.exists_isColimitDiagram_of_isWeaklyContractible
    HigherToposTheory.coherentIso_isWeaklyContractible (𝟙 SSet.coherentIso.{0})
    (fun e ↦ isIso_homMk_of_kanComplex e)

example :
    ∃ pBar : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) SSet.coherentIso.{0} ⟶
        SSet.coherentIso.{0},
      HigherToposTheory.simplicialJoinInr Δ[0] SSet.coherentIso.{0} ≫ pBar = 𝟙 _ ∧
        HigherToposTheory.IsLimitDiagram pBar := by
  have : SSet.coherentIso.{0}.KanComplex := HigherToposTheory.coherentIso_kanComplex
  exact HigherToposTheory.exists_isLimitDiagram_of_isWeaklyContractible
    HigherToposTheory.coherentIso_isWeaklyContractible (𝟙 SSet.coherentIso.{0})
    (fun e ↦ isIso_homMk_of_kanComplex e)

/- The generating isomorphism has distinct endpoints. Both extensions must restrict to this edge. -/
open HigherToposTheory in
example :
    let p : (Δ[1] : SSet.{0}) ⟶ SSet.coherentIso :=
      SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
    SSet.stdSimplex.δ (1 : Fin 2) ≫ p ≠ SSet.stdSimplex.δ (0 : Fin 2) ≫ p ∧
    (∃ q : simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ SSet.coherentIso,
      simplicialJoinInl Δ[1] Δ[0] ≫ q = p ∧ IsColimitDiagram q) ∧
    ∃ r : simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ SSet.coherentIso,
      simplicialJoinInr Δ[0] Δ[1] ≫ r = p ∧ IsLimitDiagram r := by
  have : SSet.coherentIso.{0}.KanComplex := coherentIso_kanComplex
  intro p
  refine ⟨?_, exists_isColimitDiagram_of_isWeaklyContractible isWeaklyContractible_deltaOne p
    (fun e ↦ isIso_homMk_of_kanComplex (p.app (op ⦋1⦌) e)),
    exists_isLimitDiagram_of_isWeaklyContractible isWeaklyContractible_deltaOne p
      (fun e ↦ isIso_homMk_of_kanComplex (p.app (op ⦋1⦌) e))⟩
  dsimp only [p]
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    SSet.coherentIso.hom.src_eq, SSet.coherentIso.hom.tgt_eq]
  exact SSet.yonedaEquiv.symm.injective.ne coherentIso_x₀_ne_x₁

/-! ### Positive witness 2: Constant diagram over `Idem` in non-Kan `nerve (Fin 2)` -/

example :
    HigherToposTheory.IsColimitDiagram
      (SSet.const (fin2Vertex 0) :
        HigherToposTheory.simplicialJoin LeanFormalizations.Quasicategories.Idem.{0} Δ[0] ⟶
          nerve (Fin 2)) := by
  have hK : HigherToposTheory.IsWeaklyContractible LeanFormalizations.Quasicategories.Idem.{0} :=
    HigherToposTheory.isWeaklyContractible_idem
  let p : LeanFormalizations.Quasicategories.Idem.{0} ⟶ nerve (Fin 2) :=
    SSet.const (fin2Vertex 0)
  let pBar : HigherToposTheory.simplicialJoin LeanFormalizations.Quasicategories.Idem.{0} Δ[0] ⟶
      nerve (Fin 2) := SSet.const (fin2Vertex 0)
  have hExt : HigherToposTheory.simplicialJoinInl _ Δ[0] ≫ pBar = p := rfl
  refine (HigherToposTheory.isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    hK p (isIso_homMk_const_edge _) pBar hExt).2 (isIso_homMk_const_edge _)

example :
    let p : LeanFormalizations.Quasicategories.Idem.{0} ⟶ nerve (Fin 2) :=
      SSet.const (fin2Vertex 0)
    let pBar : HigherToposTheory.simplicialJoin Δ[0] LeanFormalizations.Quasicategories.Idem.{0} ⟶
        nerve (Fin 2) := SSet.const (fin2Vertex 0)
    LeanFormalizations.Quasicategories.IsLimitCone p
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm
        ⟨pBar, rfl⟩) := by
  have hK : HigherToposTheory.IsWeaklyContractible LeanFormalizations.Quasicategories.Idem.{0} :=
    HigherToposTheory.isWeaklyContractible_idem
  let p : LeanFormalizations.Quasicategories.Idem.{0} ⟶ nerve (Fin 2) :=
    SSet.const (fin2Vertex 0)
  let pBar : HigherToposTheory.simplicialJoin Δ[0] LeanFormalizations.Quasicategories.Idem.{0} ⟶
      nerve (Fin 2) := SSet.const (fin2Vertex 0)
  refine (HigherToposTheory.isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible
    hK p (isIso_homMk_const_edge _) pBar rfl).2 (isIso_homMk_const_edge _)

/-! ### Negative control 1: Non-equivalence cone extension in `nerve (Fin 2)` -/

/-- The 2-simplex `0 ⟶ 0 ⟶ 1` in `nerve (Fin 2)` restricts on `Δ[1] = Δ{0,1}` to the constant
equivalence diagram at `0`, yet maps the cone edges `0 ⟶ 2` and `1 ⟶ 2` to the non-equivalence
`0 ⟶ 1`, so it is NOT a colimit diagram. -/
example :
    ∃ pBar : HigherToposTheory.simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ nerve (Fin 2),
      HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ pBar =
        SSet.const (fin2Vertex 0) ∧
      ¬ HigherToposTheory.IsColimitDiagram pBar := by
  let f00 : (0 : Fin 2) ⟶ 0 := 𝟙 0
  let f01 : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let σ : (nerve (Fin 2)) _⦋2⦌ := ComposableArrows.mk₂ f00 f01
  let iso : HigherToposTheory.simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ≅ (Δ[2] : SSet.{0}) :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0
  let pBar : HigherToposTheory.simplicialJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ nerve (Fin 2) :=
    iso.hom ≫ SSet.yonedaEquiv.symm σ
  have hExt : HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ pBar =
      SSet.const (fin2Vertex 0) := by
    apply SSet.yonedaEquiv.injective
    have hδ2 : HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ iso.hom =
        SSet.stdSimplex.δ (2 : Fin 3) := by
      have hinl : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 1 0).trans
        (congrArg SSet.stdSimplex.map hinl)
    have hcomp : HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ pBar =
        SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      dsimp only [pBar]
      rw [← Category.assoc, hδ2]
    rw [hcomp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    ext i
    · fin_cases i <;> rfl
  refine ⟨pBar, hExt, ?_⟩
  intro hColim
  have hall := (HigherToposTheory.isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_deltaOne
    (SSet.const (fin2Vertex 0))
    (isIso_homMk_const_edge _) pBar hExt).1 hColim
  let e : (HigherToposTheory.simplicialJoin (Δ[1] : SSet.{0}) Δ[0]) _⦋1⦌ :=
    SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ iso.inv)
  have hval : pBar.app (op ⦋1⦌) e = fin2Edge01 := by
    dsimp only [e]
    rw [← SSet.yonedaEquiv_comp]
    have hcomp : (SSet.stdSimplex.δ (0 : Fin 3) ≫ iso.inv) ≫ pBar =
        SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      dsimp only [pBar]
      rw [Category.assoc, ← Category.assoc iso.inv, iso.inv_hom_id, Category.id_comp]
    rw [hcomp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    ext i
    · fin_cases i <;> rfl
  have hiso := hall e
  rw [hval] at hiso
  exact not_isIso_homMk_fin2_01 hiso

/-- Dual negative control: the 2-simplex `0 ⟶ 1 ⟶ 1` in `nerve (Fin 2)` restricts on `Δ[1]` to
the constant equivalence diagram at `1`, yet maps cone edges to the non-equivalence `0 ⟶ 1`, so it
is NOT a limit cone. -/
example :
    ∃ (qBar : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ nerve (Fin 2))
      (hExt : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[1] ≫ qBar =
        SSet.const (fin2Vertex 1)),
      ¬ LeanFormalizations.Quasicategories.IsLimitCone
          (SSet.const (fin2Vertex 1) : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2))
          ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
            (SSet.const (fin2Vertex 1) : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2))
            ⦋0⦌).symm ⟨qBar, hExt⟩) := by
  let f01 : (0 : Fin 2) ⟶ 1 := homOfLE (Nat.zero_le 1)
  let f11 : (1 : Fin 2) ⟶ 1 := 𝟙 1
  let σ : (nerve (Fin 2)) _⦋2⦌ := ComposableArrows.mk₂ f01 f11
  let iso : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ≅ (Δ[2] : SSet.{0}) :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1
  let qBar : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ nerve (Fin 2) :=
    iso.hom ≫ SSet.yonedaEquiv.symm σ
  have hExt : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[1] ≫ qBar =
      SSet.const (fin2Vertex 1) := by
    apply SSet.yonedaEquiv.injective
    have hδ0 : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[1] ≫ iso.hom =
        SSet.stdSimplex.δ (0 : Fin 3) := by
      have hinr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 1).trans
        (congrArg SSet.stdSimplex.map hinr)
    have hcomp : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[1] ≫ qBar =
        SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      dsimp only [qBar]
      rw [← Category.assoc, hδ0]
    rw [hcomp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    ext i
    · fin_cases i <;> rfl
  refine ⟨qBar, hExt, ?_⟩
  intro hLim
  have hall := (HigherToposTheory.isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_deltaOne
    (SSet.const (fin2Vertex 1))
    (isIso_homMk_const_edge _) qBar hExt).1 hLim
  let e : (HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) Δ[1]) _⦋1⦌ :=
    SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ iso.inv)
  have hval : qBar.app (op ⦋1⦌) e = fin2Edge01 := by
    dsimp only [e]
    rw [← SSet.yonedaEquiv_comp]
    have hcomp : (SSet.stdSimplex.δ (2 : Fin 3) ≫ iso.inv) ≫ qBar =
        SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ := by
      dsimp only [qBar]
      rw [Category.assoc, ← Category.assoc iso.inv, iso.inv_hom_id, Category.id_comp]
    rw [hcomp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    ext i
    · fin_cases i <;> rfl
  have hiso := hall e
  rw [hval] at hiso
  exact not_isIso_homMk_fin2_01 hiso

/-! ### Negative control 2: Weak contractibility of `K` is essential -/

/-- For the empty simplicial set `K` (not weakly contractible), the constant right cone at `1` in
`nerve (Fin 2)` carries every edge of `K ⋆ Δ[0]` to an equivalence (every edge is degenerate at
`1`), yet fails to be a colimit diagram because `1` is not initial in `nerve (Fin 2)`. -/
example :
    let K : SSet.{0} := (⊥ : SSet.Subcomplex (Δ[0] : SSet.{0})).toSSet
    let pBar : HigherToposTheory.simplicialJoin K Δ[0] ⟶ nerve (Fin 2) :=
      SSet.const (fin2Vertex 1)
    (∀ e : (HigherToposTheory.simplicialJoin K Δ[0]) _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (pBar.app (op ⦋1⦌) e)))) ∧
    ¬ HigherToposTheory.IsColimitDiagram pBar := by
  let K : SSet.{0} := (⊥ : SSet.Subcomplex (Δ[0] : SSet.{0})).toSSet
  let pBar : HigherToposTheory.simplicialJoin K Δ[0] ⟶ nerve (Fin 2) :=
    SSet.const (fin2Vertex 1)
  refine ⟨isIso_homMk_const_edge _, ?_⟩
  intro hColim
  let p : K ⟶ nerve (Fin 2) := HigherToposTheory.simplicialJoinInl K Δ[0] ≫ pBar
  let pBar0 : HigherToposTheory.simplicialJoin K Δ[0] ⟶ nerve (Fin 2) :=
    SSet.const (fin2Vertex 0)
  have hp0 : HigherToposTheory.simplicialJoinInl K Δ[0] ≫ pBar0 = p := by
    ext n x
    exact False.elim x.property
  let c1 : (HigherToposTheory.simplicialUndercategory p) _⦋0⦌ :=
    (HigherToposTheory.simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let c0 : (HigherToposTheory.simplicialUndercategory p) _⦋0⦌ :=
    (HigherToposTheory.simplicialUndercategoryVertexEquiv p).symm ⟨pBar0, hp0⟩
  have hInit : HigherToposTheory.IsInfinityColimit p c1 := hColim
  obtain ⟨e, he_src, he_tgt⟩ := hInit.exists_hom c0
  let proj := HigherToposTheory.simplicialUndercategoryProjection p
  let pe : (nerve (Fin 2)) _⦋1⦌ := proj.app (op ⦋1⦌) e
  have hpe_src : (nerve (Fin 2)).δ 1 pe = fin2Vertex 1 := by
    have h1 := (NatTrans.naturality_apply proj (SimplexCategory.δ (1 : Fin 2)).op e).symm.trans
      (congrArg (proj.app (op ⦋0⦌)) he_src)
    refine h1.trans ?_
    dsimp only [c1, proj]
    rw [HigherToposTheory.simplicialUndercategoryVertexEquiv_symm_apply,
      ← SSet.yonedaEquiv_comp,
      HigherToposTheory.simplicialUndercategoryProjection_homEquiv,
      Equiv.apply_symm_apply]
    rfl
  have hpe_tgt : (nerve (Fin 2)).δ 0 pe = fin2Vertex 0 := by
    have h0 := (NatTrans.naturality_apply proj (SimplexCategory.δ (0 : Fin 2)).op e).symm.trans
      (congrArg (proj.app (op ⦋0⦌)) he_tgt)
    refine h0.trans ?_
    dsimp only [c0, proj]
    rw [HigherToposTheory.simplicialUndercategoryVertexEquiv_symm_apply,
      ← SSet.yonedaEquiv_comp,
      HigherToposTheory.simplicialUndercategoryProjection_homEquiv,
      Equiv.apply_symm_apply]
    rfl
  have hobj0 : pe.obj 0 = 1 :=
    congrArg (fun a : ComposableArrows (Fin 2) 0 ↦ a.obj 0) hpe_src
  have hobj1 : pe.obj 1 = 0 :=
    congrArg (fun a : ComposableArrows (Fin 2) 0 ↦ a.obj 0) hpe_tgt
  have hle : pe.obj 0 ≤ pe.obj 1 := (pe.map' 0 1 (Nat.zero_le 1)).down.down
  rw [hobj0, hobj1] at hle
  exact absurd hle (by decide)

end WeaklyContractibleColimitsExamples
