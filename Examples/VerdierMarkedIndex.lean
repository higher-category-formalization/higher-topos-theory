module

import all HigherToposTheory.Chapter7.HypercoverIndex
import Examples.HypercoverFiniteRefinement
import Mathlib.CategoryTheory.CodiscreteCategory
import LeanFormalizations.Quasicategories.FinalObjects

/-!
Two distinct degree-zero cells of the mounted split resolution give an edge with
distinct endpoints in the literal augmentation fiber.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverFiniteRefinement SplitHypercoverResolution HypercoverIndex
open LeanFormalizations.Quasicategories

noncomputable section

private abbrev Site := Codiscrete Bool
private abbrev base : Site := ⟨false⟩
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev objectClass := ObjectClass.all J base
private abbrev Y := representableSSet base
private abbrev W := resolution Y

private def source : Index objectClass :=
  ofAugmentation objectClass (𝟙 Y) (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J).1

private def target : Index objectClass :=
  ofAugmentation objectClass (toBase Y ≫ 𝟙 Y) (isSplitHypercover_toBase_comp J (𝟙 Y) StrictLocalLifting.StrictLocalAcyclic.id).1

private def zeroCell (c : Site) : Cell (stage Y 0) 0 :=
  ⟨c, ((boundary_zero ▸ Subcomplex.isInitialBot) : IsInitial (∂Δ[0] : SSet)).to _,
    SSet.const (PUnit.unit : c ⟶ base), SSet.boundary.hom_ext₀⟩

private def vertex (b : Bool) : (W.obj (op base)) _⦋0⦌ :=
  cellDecomp Y (op base) (op ⦋0⦌)
    ⟨0, zeroCell ⟨b⟩, PUnit.unit, 𝟙 _, SplitHypercoverResolution.surj_id 0⟩

private theorem vertex_ne : vertex false ≠ vertex true := by
  intro h
  have e := (cellDecomp_bijective (B := Y) (op base) (op ⦋0⦌)).injective h
  exact Bool.false_ne_true (congrArg (fun (a : Σ k, CellSimplices Y k (op base) (op ⦋0⦌)) =>
    a.2.1.1.as) e)

private theorem exists_edge :
    ∃ l : (Δ[1] : SSet) ⟶ W.obj (op base),
      SSet.stdSimplex.δ (0 : Fin 2) ≫ l ≠
        SSet.stdSimplex.δ (1 : Fin 2) ≫ l := by
  let b := boundaryOneOfVertices (vertex false) (vertex true)
  let c : (Δ[1] : SSet) ⟶ Y.obj (op base) := SSet.const (𝟙 base)
  have sq : b ≫ (toBase Y).app (op base) = (SSet.boundary 1).ι ≫ c := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro s
    exact Subsingleton.elim (α := base ⟶ base) _ _
  obtain ⟨l, hl, _⟩ := exists_toBase_lift b c sq
  refine ⟨l, ?_⟩
  have calcFace (i : Fin 2) :
      SSet.stdSimplex.δ i ≫ l =
        if i = 0 then SSet.yonedaEquiv.symm (vertex true) else SSet.yonedaEquiv.symm (vertex false) := by
    rw [← SSet.boundary.ι_ι, Category.assoc, hl]
    simpa only [Equiv.apply_symm_apply] using
      boundaryOneOfVertices_face (SSet.yonedaEquiv.symm (vertex false))
        (SSet.yonedaEquiv.symm (vertex true)) i
  rw [calcFace, calcFace]
  exact fun h => (Ne.symm vertex_ne) (SSet.yonedaEquiv.symm.injective h)

private def family {K : SSet} (l : K ⟶ W.obj (op base)) : presheafTensor Y K ⟶ W where
  app V :=
    { app n := TypeCat.ofHom fun x => ((W.map (show V.unop ⟶ base from x.1).op).app n) (l.app n x.2)
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨g, k⟩
        change (W.map g.op).app n (l.app n (K.map f k)) = _
        rw [l.naturality_apply]
        exact (W.map g.op).naturality_apply f (l.app m k) }
  naturality V V' f := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨g, k⟩
    change (W.map (f.unop ≫ g).op).app n (l.app n k) =
      (W.map f).app n ((W.map g.op).app n (l.app n k))
    rw [op_comp, W.map_comp]
    rfl

private theorem family_augmented {K : SSet} (l : K ⟶ W.obj (op base)) :
    family l ≫ target.obj.hom = presheafTensorFst Y K ≫ source.obj.hom := by
  apply NatTrans.ext
  funext V
  ext n x
  exact Subsingleton.elim (α := V.unop ⟶ base) _ _

/-- The two endpoints of this actual enriched Hom simplex are distinct. -/
private theorem moving :
    ∃ h : (Δ[1] : SSet) ⟶ (source ⟶[SSet] target),
      SSet.stdSimplex.δ (0 : Fin 2) ≫ h ≠
        SSet.stdSimplex.δ (1 : Fin 2) ≫ h := by
  obtain ⟨l, hl⟩ := exists_edge
  let h := (familyEquiv source target Δ[1]).symm ⟨family l, family_augmented l⟩
  refine ⟨h, ?_⟩
  intro e
  have ht := congrArg (fun k => (familyEquiv source target Δ[0] k).val) e
  rw [familyEquiv_parameter, familyEquiv_parameter] at ht
  have hh : (familyEquiv source target Δ[1] h).val = family l :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [hh] at ht
  apply hl
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  have ev := congrArg (fun (f : presheafTensor Y Δ[0] ⟶ W) =>
    (f.app (op base)).app (op ⦋0⦌) (𝟙 base, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet)))) ht
  let pt := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet))
  change (W.map (𝟙 base).op).app (op ⦋0⦌) (l.app (op ⦋0⦌) ((SSet.stdSimplex.δ 0).app _ pt)) =
    (W.map (𝟙 base).op).app (op ⦋0⦌) (l.app (op ⦋0⦌) ((SSet.stdSimplex.δ 1).app _ pt)) at ev
  rw [op_id, W.map_id] at ev
  simpa only [NatTrans.id_app, ConcreteCategory.id_apply, pt, ← SSet.yonedaEquiv_comp,
    Category.id_comp] using ev

end

end HigherToposTheory.HypercoverIndexExample
