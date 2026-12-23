module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityDiagonalPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

private abbrev rows := relativeCategoryRows i F x

private abbrev H := markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x
private abbrev scalarCell (n : ℕ) := relativeFatWeight n ⊗ relativeFatValue i F x n

private def valueToCell {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋m⦌)) n) :
    (scalarCell i F x n).obj.obj (op ⦋m⦌) :=
  (stdSimplex.objEquiv.symm s, (markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋m⦌) n).symm a)

private theorem relativeFatChart_valueToCell {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋m⦌)) n) :
    (relativeFatChart i F x n).hom.app _ (valueToCell i F x s a) =
      FreshIdentity.diagonalChart (rows i F x) s a := by
  change FreshIdentity.diagonalChart (rows i F x) _ _ = FreshIdentity.diagonalChart (rows i F x) _ _
  rw [show stdSimplex.objEquiv (valueToCell i F x s a).1 = s from Equiv.apply_symm_apply _ _,
    show markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋m⦌) n (valueToCell i F x s a).2 = a
      from Equiv.apply_symm_apply _ _]

private theorem relativeFatChart_exists_marked
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeFreshMixedMarkedNerve i F x).obj)
    (h : e ∈ (relativeFreshMixedMarkedNerve i F x).marked) :
    ∃ (n : ℕ) (z : (Δ[1] : SSet.{u}) ⟶ (scalarCell i F x n).obj),
      z ∈ (scalarCell i F x n).marked ∧ z ≫ (relativeFatChart i F x n).hom = e := by
  obtain ⟨n, s, a, hb, ha⟩ := exists_coefficientMarked_diagonalChart i F x e
    ((relativeFreshLastMarked_iff i F x e).1 h)
  let z : (Δ[1] : SSet.{u}) ⟶ (scalarCell i F x n).obj := SSet.yonedaEquiv.symm (valueToCell i F x s a)
  refine ⟨n, z, ?_, SSet.yonedaEquiv.injective ?_⟩
  · apply (mem_tensorObj_marked_iff _ _ z).2
    refine ⟨Set.mem_univ _, (markedExtendedBarDegree_mem_iff_finalCoefficient i F x n _).2 ?_⟩
    unfold extendedEdgeCoefficientMarked
    rw [SSet.yonedaEquiv_comp]
    have hz : SSet.yonedaEquiv z = valueToCell i F x s a := Equiv.apply_symm_apply _ _
    exact (show markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋1⦌) n
        ((snd (relativeFatWeight n) (relativeFatValue i F x n)).hom.app _ (SSet.yonedaEquiv z)) = a by
      rw [hz]
      exact Equiv.apply_symm_apply _ _) ▸ ha
  · rw [SSet.yonedaEquiv_comp]
    have hz : SSet.yonedaEquiv z = valueToCell i F x s a := Equiv.apply_symm_apply _ _
    rw [hz, relativeFatChart_valueToCell]
    exact hb.symm

variable {Y : MarkedSSet.{u}}
  (f : ∀ n, relativeFatWeight n ⊗ relativeFatValue i F x n ⟶ Y)
  (hf : ∀ {m n} (k : ⦋m⦌ ⟶ ⦋n⦌) [Mono k],
    (sharp.map (stdSimplex.map k) ▷ relativeFatValue i F x n) ≫ f n =
      (relativeFatWeight m ◁
        (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x).map k.op) ≫ f m)

private def relativeFatDescValue {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋m⦌)) n) :
    Y.obj.obj (op ⦋m⦌) :=
  (f n).hom.app _ (valueToCell i F x s a)

include hf in
private theorem relativeFatDescValue_face {m n j : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌) (k : ⦋n⦌ ⟶ ⦋j⦌) [Mono k]
    (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋m⦌)) j) :
    relativeFatDescValue i F x f (s ≫ k) a =
      relativeFatDescValue i F x f s ((SimplexCategory.toCat.map k).toFunctor ⋙ a) := by
  let d := op ⦋m⦌
  let e := markedExtendedBarDegreeRelativeNerveEquiv i F x d j
  let e' := markedExtendedBarDegreeRelativeNerveEquiv i F x d n
  have h := congrArg
    (fun f : relativeFatWeight n ⊗ relativeFatValue i F x j ⟶ Y ↦
      f.hom.app d (stdSimplex.objEquiv.symm s, e.symm a)) (hf k)
  have he : (((H i F x).map k.op).hom.app d (e.symm a)) =
      e'.symm ((SimplexCategory.toCat.map k).toFunctor ⋙ a) := by
    apply e'.injective
    rw [Equiv.apply_symm_apply]
    exact (markedExtendedBarDegreeRelativeNerveEquiv_horizontal i F x d k (e.symm a)).trans
      (congrArg ((SimplexCategory.toCat.map k).toFunctor ⋙ ·) (e.apply_symm_apply a))
  change (f j).hom.app d (stdSimplex.objEquiv.symm (s ≫ k), e.symm a) =
    (f n).hom.app d (stdSimplex.objEquiv.symm s, ((H i F x).map k.op).hom.app d (e.symm a)) at h
  rwa [he] at h

private theorem relativeFatDescValue_vertical {l m n : ℕ} (k : op ⦋m⦌ ⟶ op ⦋l⦌)
    (s : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋m⦌)) n) :
    Y.obj.map k (relativeFatDescValue i F x f s a) =
      relativeFatDescValue i F x f (k.unop ≫ s) (a ⋙ (markedBarRelativeDegreeMap i F x k)) := by
  let e := markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋m⦌) n
  let e' := markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋l⦌) n
  have h := ConcreteCategory.congr_hom ((f n).hom.naturality k)
    (valueToCell i F x s a)
  have he : (relativeFatValue i F x n).obj.map k (e.symm a) =
      e'.symm (a ⋙ (markedBarRelativeDegreeMap i F x k)) := by
    apply e'.injective
    rw [Equiv.apply_symm_apply]
    exact (markedExtendedBarDegreeRelativeNerveEquiv_naturality i F x _ n k (e.symm a)).trans
      (congrArg (· ⋙ markedBarRelativeDegreeMap i F x k) (e.apply_symm_apply a))
  change (f n).hom.app (op ⦋l⦌)
      (stdSimplex.objEquiv.symm (k.unop ≫ s), (relativeFatValue i F x n).obj.map k (e.symm a)) =
    Y.obj.map k (relativeFatDescValue i F x f s a) at h
  rw [he] at h
  exact h.symm

private def relativeFatDescUnderlying : (relativeFreshMixedMarkedNerve i F x).obj ⟶ Y.obj :=
  FreshIdentity.diagonalDesc (rows i F x) (relativeFatDescValue i F x f)
    (relativeFatDescValue_face i F x f hf) (relativeFatDescValue_vertical i F x f)

private theorem relativeFatChart_descUnderlying (n : ℕ) :
    (relativeFatChart i F x n).hom ≫ relativeFatDescUnderlying i F x f hf = (f n).hom := by
  apply NatTrans.ext
  funext d
  obtain ⟨m, rfl⟩ : ∃ n, d = op ⦋n⦌ := ⟨d.unop.len, congrArg op (SimplexCategory.mk_len _).symm⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨s, a⟩
  let t := stdSimplex.objEquiv s
  let b := markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋m⦌) n a
  have h := FreshIdentity.diagonalDesc_chart (rows i F x) (relativeFatDescValue i F x f)
    (relativeFatDescValue_face i F x f hf) (relativeFatDescValue_vertical i F x f) t b
  change (relativeFatDescUnderlying i F x f hf).app _ (FreshIdentity.diagonalChart (rows i F x) t b) =
    (f n).hom.app _ (s, a)
  exact h.trans (congrArg (fun v ↦ (f n).hom.app _ v)
    (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)))

/-- The actual sharp cells exhibit the fresh marked diagonal as their
fat coend, with exact preservation of its original coefficient marks. -/
def relativeFatDesc : relativeFreshMixedMarkedNerve i F x ⟶ Y where
  hom := relativeFatDescUnderlying i F x f hf
  map_mem {e} h := by
    obtain ⟨n, z, hz, rfl⟩ := relativeFatChart_exists_marked i F x e h
    rw [Category.assoc, relativeFatChart_descUnderlying]
    exact (f n).map_mem hz

/-- The universal map has the required restriction on each original
sharp fat cell. -/
theorem relativeFatChart_desc (n : ℕ) :
    relativeFatChart i F x n ≫ relativeFatDesc i F x f hf = f n :=
  MarkedSSet.hom_ext (relativeFatChart_descUnderlying i F x f hf n)

/-- The actual original sharp cells detect equality of maps out of the
fresh marked diagonal. -/
theorem relativeFatChart_hom_ext {g h : relativeFreshMixedMarkedNerve i F x ⟶ Y}
    (w : ∀ n, relativeFatChart i F x n ≫ g = relativeFatChart i F x n ≫ h) : g = h := by
  apply MarkedSSet.hom_ext
  apply FreshIdentity.diagonalNerve_hom_ext (rows i F x)
  intro m n s a
  have e := congrArg
    (fun f : relativeFatWeight n ⊗ relativeFatValue i F x n ⟶ Y ↦
      f.hom.app (op ⦋m⦌) (valueToCell i F x s a)) (w n)
  change g.hom.app _ ((relativeFatChart i F x n).hom.app _ (valueToCell i F x s a)) =
    h.hom.app _ ((relativeFatChart i F x n).hom.app _ (valueToCell i F x s a)) at e
  rwa [relativeFatChart_valueToCell] at e

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
