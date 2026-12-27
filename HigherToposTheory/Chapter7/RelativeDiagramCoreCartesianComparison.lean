module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
import all HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import HigherToposTheory.Chapter3.CartesianExponentials

/-! Postcomposition with a Cartesian map acts on the original relative diagram cores,
and on strict fibres it acts by postcomposition on diagrams in the original fibres. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {E E' S : SSet.{u}} {p : E ⟶ S} {q : E' ⟶ S} {f : E ⟶ E'}

private def relativeDiagramCotensorPostcompose (w : f ≫ q = p) (K : SSet.{u}) :
    leftFibrationCotensor p K ⟶ leftFibrationCotensor q K :=
  pullback.lift (relativeDiagramForgetBase p K ≫ (ihom K).map f)
    (leftFibrationCotensorProjection p K) (by
      rw [Category.assoc, ← Functor.map_comp, w]
      exact pullback.condition)

@[reassoc]
private theorem relativeDiagramCotensorPostcompose_fst (w : f ≫ q = p) (K : SSet.{u}) :
    relativeDiagramCotensorPostcompose w K ≫ relativeDiagramForgetBase q K =
      relativeDiagramForgetBase p K ≫ (ihom K).map f :=
  pullback.lift_fst _ _ _

private theorem relativeDiagramCotensorPostcompose_base (w : f ≫ q = p) (K : SSet.{u}) :
    relativeDiagramCotensorPostcompose w K ≫ leftFibrationCotensorProjection q K =
      leftFibrationCotensorProjection p K :=
  pullback.lift_snd _ _ _

private theorem isCartesianEdge_relativeDiagramCotensorPostcompose
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (K : SSet.{u}) (e : Δ[1] ⟶ leftFibrationCotensor p K)
    (he : IsCartesianEdge (leftFibrationCotensorProjection p K) e) :
    IsCartesianEdge (leftFibrationCotensorProjection q K) (e ≫ relativeDiagramCotensorPostcompose w K) := by
  apply (isCartesianEdge_relativeDiagrams_iff hq K _).2
  intro k
  simp only [Category.assoc, relativeDiagramCotensorPostcompose_fst_assoc, ihom_map_comp_evalAtVertex]
  simpa only [Category.assoc] using hf _ ((isCartesianEdge_relativeDiagrams_iff hp K e).1 he k)

/-- The map of actual relative diagram cores induced by a Cartesian map over the same base. -/
def relativeDiagramCorePostcompose
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (K : SSet.{u}) :
    relativeDiagramCore p K ⟶ relativeDiagramCore q K :=
  cartesianCoreMap (relativeDiagramCotensorPostcompose w K)
    (isCartesianEdge_relativeDiagramCotensorPostcompose hp hq w hf K)

@[reassoc]
private theorem relativeDiagramCorePostcompose_ι
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (K : SSet.{u}) :
    relativeDiagramCorePostcompose hp hq w hf K ≫
        (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι =
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫
        relativeDiagramCotensorPostcompose w K :=
  cartesianCoreMap_ι _ _

/-- Postcomposition keeps the original base parameter. -/
theorem relativeDiagramCorePostcompose_base
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (K : SSet.{u}) :
    relativeDiagramCorePostcompose hp hq w hf K ≫ relativeDiagramCoreBase q K =
      relativeDiagramCoreBase p K := by
  rw [← Category.assoc, relativeDiagramCorePostcompose_ι, Category.assoc,
    relativeDiagramCotensorPostcompose_base]

set_option backward.isDefEq.respectTransparency false in
/-- On strict vertex fibres, postcomposition is the core of the functor induced by the
actual base change of the original morphism. -/
theorem relativeDiagramCoreFiberIso_postcompose [S.Quasicategory]
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (K : SSet.{u}) (b : Δ[0] ⟶ S) :
    baseChangeMap (relativeDiagramCorePostcompose_base hp hq w hf K) b ≫
        (relativeDiagramCoreFiberIso hq K b).hom =
      (relativeDiagramCoreFiberIso hp K b).hom ≫
        equivalenceCoreMap ((ihom K).map (baseChangeMap w b)) := by
  let : Mono b := stdSimplex.isTerminalObj₀.mono_from b
  apply (cancel_mono ((equivalenceCore ((ihom K).obj (pullback q b))).ι ≫
    (ihom K).map (pullback.fst q b))).1
  simp only [Category.assoc, relativeDiagramCoreFiberIso_hom_fst, baseChangeMap_fst_assoc,
    relativeDiagramCorePostcompose_ι_assoc, relativeDiagramCotensorPostcompose_fst,
    equivalenceCoreMap_ι_assoc]
  rw [← Functor.map_comp, baseChangeMap_fst, Functor.map_comp,
    ← Category.assoc (equivalenceCore _).ι,
    ← Category.assoc (relativeDiagramCoreFiberIso hp K b).hom,
    relativeDiagramCoreFiberIso_hom_fst]
  simp only [Category.assoc]

end
end HigherToposTheory
