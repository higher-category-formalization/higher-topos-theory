module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalCoreInclusion
public import HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCoreNerve
import all HigherToposTheory.Chapter3.MarkedMixedRealizationFlatDiagonal
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalCore
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open LeanFormalizations.CompleteSegalSpaces MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

private abbrev U := markedBarRelativeBisimplicial i (markedCoreDiagram F) x
private abbrev V := markedBarRelativeBisimplicial i F x

/-- Assemble the original core inclusion into a map of relative
bisimplicial nerves. -/
def markedBarRelativeCoreNerveInclude : markedBarRelativeBisimplicial i (markedCoreDiagram F) x ⟶
    markedBarRelativeBisimplicial i F x where
  app d := nerveFunctor.map (markedBarRelativeCoreInclude i F x d).toCatHom
  naturality d e k := by
    change nerveFunctor.map (markedBarRelativeDegreeMap i (markedCoreDiagram F) x k).toCatHom ≫ _ =
      _ ≫ nerveFunctor.map (markedBarRelativeDegreeMap i F x k).toCatHom
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg (nerveFunctor.{u, u}).map
      (Cat.ext (markedBarRelativeCoreInclude_vertical i F x k).symm)

private def relativeLastMarked
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (V i F x)) : Prop :=
  let a := SSet.yonedaEquiv e
  let c := (a.obj (Fin.last 1)).2
  SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked

private theorem relativeLastMarked_iff_coreEdge
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (V i F x)) :
    relativeLastMarked i F x e ↔
      ∃ q : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (U i F x),
        q ≫ markedBarDiagonalFunctor.map (markedBarRelativeCoreNerveInclude i F x) = e := by
  let a := SSet.yonedaEquiv e
  let c := markedBarRelativeChainEquiv a
  let G := markedBarRelativeCoreChainEquiv i F x 1 (op ⦋1⦌)
  have hm : relativeLastMarked i F x e ↔
      c.2.2 ∈ (markedCore (F.value (i.obj (c.1.obj (Fin.last 1))))).obj (op ⦋1⦌) :=
    (edge_mem_markedCore_iff _ _).symm
  rw [hm]
  constructor
  · intro h
    let a' := (G.symm ⟨c, h⟩).toRelativeCategory
    let q : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (U i F x) := SSet.yonedaEquiv.symm a'
    refine ⟨q, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp]
    change _ = a
    have hq : SSet.yonedaEquiv q = a' := Equiv.apply_symm_apply _ _
    rw [hq]
    change a' ⋙ markedBarRelativeCoreInclude i F x (op ⦋1⦌) = a
    have h' := markedBarRelativeCoreInclude_chain i F x (op ⦋1⦌) 1 (G.symm ⟨c, h⟩)
    change a' ⋙ markedBarRelativeCoreInclude i F x (op ⦋1⦌) = ((G (G.symm ⟨c, h⟩)).val).toRelativeCategory at h'
    rw [Equiv.apply_symm_apply] at h'
    exact h'.trans (markedBarRelativeChainEquiv.symm_apply_apply a)
  · rintro ⟨q, hq⟩
    have h := congrArg SSet.yonedaEquiv hq
    rw [SSet.yonedaEquiv_comp] at h
    let z := markedBarRelativeChainEquiv (SSet.yonedaEquiv q)
    have hz : z.toRelativeCategory = SSet.yonedaEquiv q :=
      markedBarRelativeChainEquiv.symm_apply_apply _
    change SSet.yonedaEquiv q ⋙ markedBarRelativeCoreInclude i F x (op ⦋1⦌) = a at h
    rw [← hz, markedBarRelativeCoreInclude_chain] at h
    have hh := congrArg markedBarRelativeChainEquiv h
    change markedBarRelativeChainEquiv (markedBarRelativeChainEquiv.symm (G z).val) = c at hh
    have hc : (G z).val = c := (Equiv.apply_symm_apply _ _).symm.trans hh
    exact hc ▸ (G z).property

private theorem relativeLastMarked_outerDegenerate
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (V i F x))
    (h : e ∈ (flatWeightedDiagonal (V i F x)).marked) :
    relativeLastMarked i F x e := by
  obtain ⟨a, ha⟩ := h
  let c := (a.obj (Fin.last 1)).2
  let k := (SimplexCategory.σ (0 : Fin 1)).op
  have hc : SSet.yonedaEquiv e = a ⋙ markedBarRelativeDegreeMap i F x k := ha.symm
  unfold relativeLastMarked
  rw [hc]
  change SSet.yonedaEquiv.symm ((F.diagram.presheaf.value (i.obj c.label)).map k c.coefficient) ∈
    (F.value (i.obj c.label)).marked
  have hconst : SSet.yonedaEquiv (SSet.const c.coefficient : Δ[1] ⟶ (F.value (i.obj c.label)).obj) =
      (F.diagram.presheaf.value (i.obj c.label)).map k c.coefficient := by
    rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
      SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  rw [← hconst]
  exact (Equiv.symm_apply_apply _ _).symm ▸ (F.value (i.obj c.label)).const_mem c.coefficient

private def diagonalTransposeIso (X : SimplicialObject SSet.{u}) :
    markedBarDiagonalFunctor.obj (transposeSimplicialSpace X) ≅ markedBarDiagonalFunctor.obj X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {d e} k ↦ by
    change (X.obj d).map k ≫ (X.map k).app e ≫ 𝟙 _ =
      𝟙 _ ≫ (X.map k).app d ≫ (X.obj e).map k
    rw [Category.id_comp, Category.comp_id]
    exact (X.map k).naturality k)

private def nativeDiagonalIso :
    markedBarDiagonalFunctor.obj (evaluatedExtendedBar i F x ⋙ MarkedSSet.forget) ≅
      markedBarDiagonalFunctor.obj (V i F x) :=
  markedBarDiagonalFunctor.mapIso (markedExtendedBarRelativeBisimplicialIso i F x) ≪≫
    diagonalTransposeIso (V i F x)

private theorem nativeDiagonalIso_marked
    (e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj (evaluatedExtendedBar i F x ⋙ MarkedSSet.forget)) :
    e ∈ (markSubcomplex (markedHorizontalCoreDiagonal (evaluatedExtendedBar i F x))).marked ↔
      e ≫ (nativeDiagonalIso i F x).hom ∈ (mixedDiagonalMarking (markedBarRelativeCoreNerveInclude i F x)).marked := by
  let k := (nativeDiagonalIso i F x).hom
  let a := SSet.yonedaEquiv e
  let V' := ((evaluatedExtendedBar i F x).obj (op ⦋1⦌)).obj
  let b : (Δ[1] : SSet.{u}) ⟶ V' := SSet.yonedaEquiv.symm a
  have he : SSet.yonedaEquiv (e ≫ k) =
      markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋1⦌) 1 (SSet.yonedaEquiv b) := by
    rw [SSet.yonedaEquiv_comp]
    change markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋1⦌) 1 a = _
    have ha : SSet.yonedaEquiv (X := V') b = a := Equiv.apply_symm_apply _ _
    exact congrArg (markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋1⦌) 1) ha.symm
  have hm : relativeLastMarked i F x (e ≫ k) ↔ extendedEdgeCoefficientMarked i F x 1 b := by
    unfold relativeLastMarked extendedEdgeCoefficientMarked
    rw [he]
  refine (markedHorizontalCoreDiagonal_mem (evaluatedExtendedBar i F x) e).trans ?_
  change b ∈ ((extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋1⦌))).marked ↔ _
  refine (markedExtendedBarDegree_mem_iff_finalCoefficient i F x 1 b).trans (hm.symm.trans ⟨?_, ?_⟩)
  · intro he'
    exact Or.inr ((relativeLastMarked_iff_coreEdge i F x _).1 he')
  · rintro (he' | he')
    · exact relativeLastMarked_outerDegenerate i F x _ he'
    · exact (relativeLastMarked_iff_coreEdge i F x _).2 he'

/-- The flat and sharp core union recovers the actual diagonal marking
of the evaluated original enriched left extension. -/
def markedExtendedBarDiagonalMixedIso :
    markSubcomplex (markedHorizontalCoreDiagonal
      (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x)) ≅
        mixedDiagonalMarking (markedBarRelativeCoreNerveInclude i F x) where
  hom := ⟨(nativeDiagonalIso i F x).hom, fun {e} h ↦
    (nativeDiagonalIso_marked i F x e).1 h⟩
  inv := ⟨(nativeDiagonalIso i F x).inv, fun {e} h ↦ by
    apply (nativeDiagonalIso_marked i F x _).2
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  hom_inv_id := MarkedSSet.hom_ext (nativeDiagonalIso i F x).hom_inv_id
  inv_hom_id := MarkedSSet.hom_ext (nativeDiagonalIso i F x).inv_hom_id

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
