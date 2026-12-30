module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalBoundary
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonIntervalWords
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonOldIntervals
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrow
import all Examples.WeakExponentialEndComparisonRelativeEdge
import all Examples.WeakExponentialEndComparisonDescent

/-!
The entry from the left copy of `[0,2]` to the right copy of `[1,1]`
is changed from zero to two, on every simplex containing this pair.
The entire boundary still comes from a cylinder. A stationary-boundary
normalization must change the interior edge `[0,2] → [1,1]` or another
presentation of the same cut.
-/
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open HigherToposTheory.WeakExponentialLimit.IntervalShell
open scoped Simplicial
noncomputable section

private abbrev tri := (Δ[2] : SSet.{0})
private abbrev arr := twistedArrow tri
private abbrev matrices := twistedArrow matrixSet
private abbrev bd := Functor.whiskerLeft twistedArrowOrdinal.op (boundary.{0} 2).ι
private def row : tri ⟶ matrixSet := SSet.yonedaEquiv.symm (fun i _ ↦ i)
private abbrev base := twistedCylinder (fst tri (Δ[1] : SSet.{0}) ≫ row)

private def altered (u v : Vertex 2) : Prop := tag u = 1 ∧ tag v = 2 ∧
  lo u = 0 ∧ hi u = 2 ∧ lo v = 1 ∧ hi v = 1

open Classical in
private def entryAt {d : SimplexCategory} (x : arr.obj (op d)) : matrices.obj (op d) :=
  let w := terminal (stdSimplex.objEquiv x)
  fun i j ↦ if altered (w i) (w j) then 2 else base.app (op d) x i j

private def interiorSection : arr ⟶ matrices where
  app d := ↾fun x ↦ entryAt (d := d.unop) x
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ f
    apply ConcreteCategory.hom_ext
    intro x
    funext i j
    let p := (twistedArrowOrdinal.map f.unop).toOrderHom
    change entryAt (arr.map f x) i j = entryAt x (p i) (p j)
    have eq : terminal (stdSimplex.objEquiv (arr.map f x)) =
        HornShell.pre (terminal (stdSimplex.objEquiv x)) (twistedArrowOrdinal.map f.unop) :=
      terminal_pre (stdSimplex.objEquiv x) f.unop
    simp only [entryAt,base.naturality_apply]
    erw [eq]
    rfl

private theorem boundary_fixed : bd ≫ interiorSection = bd ≫ base := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  funext i j
  let y := stdSimplex.objEquiv (bd.app (op d) x)
  have h : ¬ altered (terminal y i) (terminal y j) := by
    obtain ⟨k,hk⟩ := (mem_boundary_iff_notMem_range x.val).mp x.property
    obtain ⟨a,b,rfl⟩ := cover i
    obtain ⟨c,e,rfl⟩ := cover j
    rw [terminal_block,terminal_block]
    intro g
    cases b <;> cases e <;>
      simp [altered,tag,IntervalShell.lo,IntervalShell.hi,IntervalShell.first,IntervalShell.last,oldL,oldR] at g
    apply hk
    fin_cases k
    · exact ⟨_,g.1⟩
    · exact ⟨_,g.2.2.1⟩
    · exact ⟨_,g.2.1⟩
  exact ite_eq_right h

private theorem source_row : interiorSection ≫ twistedArrowSource matrixSet = twistedArrowSource tri ≫ row := by
  have h : base ≫ twistedArrowSource matrixSet = twistedArrowSource tri ≫ row := by
    rw [twistedCylinder_source, ι₀_fst_assoc]
  rw [← h]
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  funext i j
  let y := stdSimplex.objEquiv x
  have k : tag (terminal y (l j)) = 1 := by
    change tag (terminal y (block d j false)) = 1
    rw [terminal_block]; rfl
  exact ite_eq_right (show ¬ altered (terminal y (l i)) (terminal y (l j)) from
    fun u ↦ (by decide : (1 : Fin 4) ≠ 2) (k.symm.trans u.2.1))

private theorem target_row : interiorSection ≫ twistedArrowTarget matrixSet =
    twistedArrowTarget tri ≫ opFunctor.map row := by
  have h : base ≫ twistedArrowTarget matrixSet = twistedArrowTarget tri ≫ opFunctor.map row := by
    rw [twistedCylinder_target, ι₁_fst_assoc]
  rw [← h]
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply opObjEquiv.injective
  funext i j
  let y := stdSimplex.objEquiv x
  have k : tag (terminal y (r i)) = 2 := by
    have e : r i = block d i.rev true := by simp [block]
    rw [e,terminal_block]; rfl
  exact ite_eq_right (show ¬ altered (terminal y (r i)) (terminal y (r j)) from
    fun u ↦ (by decide : (2 : Fin 4) ≠ 1) (k.symm.trans u.1))

private theorem interior_missed : ¬ CutCompatible interiorSection := by
  let x : arr _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 1)
  let y : arr _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 1 ≫
    SimplexCategory.σ 1 ≫ SimplexCategory.δ 2)
  let j : ⦋1⦌ ⟶ twistedArrowOrdinal.obj ⦋1⦌ := SimplexCategory.δ 1 ≫ SimplexCategory.δ 3
  intro h
  have e := h (d := ⦋1⦌) (e := ⦋1⦌) x y j j (by
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      refine DFunLike.ext _ _ fun i ↦ ?_
      fin_cases i <;> rfl
    · rfl)
  let p := block ⦋1⦌ 0 false
  let q := block ⦋1⦌ 1 true
  have he : entryAt x p q = entryAt y p q := congrArg (fun t : matrixSet _⦋1⦌ ↦ t 0 1) e
  unfold entryAt p q at he
  erw [terminal_block,terminal_block,terminal_block,terminal_block] at he
  rw [ite_eq_left ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ite_eq_right (fun u ↦ (by decide : (1 : Fin 3) ≠ 2) u.2.2.2.1)] at he
  exact (by decide : (2 : Fin 3) ≠ 0) he

private theorem movingTriangle :
    ∃ H : arr ⊗ Δ[1] ⟶ matrices, IsCutNormalization interiorSection H ∧
      ι₀ ≫ H ≠ interiorSection ∧ bd ▷ Δ[1] ≫ H = fst _ _ ≫ bd ≫ interiorSection := by
  let : matrixSet.Quasicategory := matrixQuasi
  have hn : CutNormalized (bd ≫ interiorSection) := by
    rw [boundary_fixed]
    exact (cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder _)).restrict _
  obtain ⟨H, h, w⟩ := normalizesRel_boundary interiorSection source_row target_row hn
  refine ⟨H, h, ?_, w⟩
  intro e
  have n := h.2.2
  rw [e] at n
  exact interior_missed (cutCompatible_iff_cutNormalized.mpr n)

end
