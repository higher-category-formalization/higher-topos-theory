module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationAdjunction
public import HigherToposTheory.Chapter3.MarkedHorizontalDiagonalCells
import all HigherToposTheory.Chapter3.MarkedHorizontalDiagonalCells
import all HigherToposTheory.Chapter3.MarkedMixedRealizationAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : SimplicialObject SSet.{u})

private abbrev d₀ : SimplexCategoryᵒᵖ := op ⦋0⦌
private abbrev d₁ : SimplexCategoryᵒᵖ := op ⦋1⦌
private abbrev s₀ : d₀ ⟶ d₁ := (SimplexCategory.σ (0 : Fin 1)).op
private abbrev ΔX := markedBarDiagonalFunctor.obj X

/-- In the mixed diagonal with flat outer weights, a marked edge is
degenerate in the outer direction. -/
def flatWeightedDiagonal : MarkedSSet.{u} where
  obj := ΔX X
  marked := {e | ∃ a : (X.obj d₀).obj d₁, (X.map s₀).app d₁ a = SSet.yonedaEquiv e}
  const_mem v := by
    refine ⟨(X.obj d₀).map s₀ v, ?_⟩
    have h := (X.map s₀).naturality_apply s₀ v
    change (X.map s₀).app d₁ ((X.obj d₀).map s₀ v) = SSet.yonedaEquiv (SSet.const v)
    rw [h]
    rw [← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
      SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl

private abbrev H := X ⋙ sharp

private def flatDiagonalCell (q : SimplexCategory) :
    flat.obj (stdSimplex.obj q) ⊗ sharp.obj (X.obj (op q)) ⟶ flatWeightedDiagonal X where
  hom := diagonalCellUnderlying (H X) q
  map_mem {e} he := by
    let z := SSet.yonedaEquiv e
    let w := fst (flat.obj (stdSimplex.obj q)) (sharp.obj (X.obj (op q)))
    have hw : e ≫ w.hom ∈ (flat.obj (stdSimplex.obj q)).marked := he.1
    obtain ⟨a, ha⟩ := (mem_flat_marked_iff _ _).1 hw
    let t : ⦋0⦌ ⟶ q := stdSimplex.objEquiv a
    have ht : stdSimplex.objEquiv z.1 = SimplexCategory.σ (0 : Fin 1) ≫ t := by
      have h := congrArg SSet.yonedaEquiv ha
      rw [SSet.yonedaEquiv_comp] at h
      change SSet.yonedaEquiv (SSet.const a : Δ[1] ⟶ _) = z.1 at h
      rw [← h, ← SSet.comp_const (SSet.stdSimplex.σ (0 : Fin 1)),
        SSet.stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    refine ⟨(X.map t.op).app d₁ z.2, ?_⟩
    rw [SSet.yonedaEquiv_comp]
    change (X.map s₀).app d₁ ((X.map t.op).app d₁ z.2) =
      (X.map (stdSimplex.objEquiv z.1).op).app d₁ z.2
    rw [ht, op_comp, X.map_comp]
    rfl

private def F := (weightedDiagrams (stdSimplex ⋙ flat)).obj X

private theorem flatDiagonalCell_dinatural {p q : SimplexCategory} (f : p ⟶ q) :
    ((F X).map f.op).app p ≫ flatDiagonalCell X p = ((F X).obj (op q)).map f ≫ flatDiagonalCell X q := by
  apply MarkedSSet.hom_ext
  have h := markedHorizontalDiagonalCell_dinatural (H X) f
  have h' := congrArg MarkedSSet.Hom.hom h
  exact h'

private def flatDiagonalCocone : coend (F X) ⟶ flatWeightedDiagonal X :=
  coend.desc (F := F X) (flatDiagonalCell X) (fun {_ _} f ↦ flatDiagonalCell_dinatural X f)

private def sharpReplacementFamily : SharpHorizontalCellFamily (H X) (sharp.obj ((coend (F X)).obj)) where
  cell q := (sharpHomEquiv _ _).symm (coend.ι (F X) q).hom
  dinatural f := by
    apply MarkedSSet.hom_ext
    have h := coend.condition (F X) f
    have h' := congrArg MarkedSSet.Hom.hom h
    exact h'

private def flatDiagonalCoconeInv : flatWeightedDiagonal X ⟶ coend (F X) where
  hom := markedHorizontalDiagonalDescUnderlying (H X) (Z := sharp.obj ((coend (F X)).obj))
    (sharpReplacementFamily X)
  map_mem {e} he := by
    obtain ⟨a, ha⟩ := he
    let k := SimplexCategory.σ (0 : Fin 1)
    let j := coend.ι (F X) ⦋0⦌
    let j' := coend.ι (F X) ⦋1⦌
    let c : (Δ[1] : SSet.{u}) ⟶ (flat.obj (stdSimplex.obj ⦋0⦌) ⊗ sharp.obj (X.obj d₀)).obj :=
      SSet.yonedaEquiv.symm ((stdSimplex.map k).app d₁ (identitySimplex d₁), a)
    have hc : c ∈ (flat.obj (stdSimplex.obj ⦋0⦌) ⊗ sharp.obj (X.obj d₀)).marked := by
      apply (mem_tensorObj_marked_iff _ _ _).2
      refine ⟨?_, trivial⟩
      have hm := (flat.obj (stdSimplex.obj ⦋0⦌)).comp_vertex_mem
        (stdSimplex.σ (0 : Fin 1)) (𝟙 _)
      have hz : stdSimplex.σ (0 : Fin 1) ≫ 𝟙 _ =
          c ≫ (fst (flat.obj (stdSimplex.obj ⦋0⦌)) (sharp.obj (X.obj d₀))).hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact hz ▸ hm
    have h₀ := coend.condition (F X) k
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom h₀) d₁)
      ((identitySimplex d₁, a) : ((F X).obj d₀ |>.obj ⦋1⦌).obj.obj d₁)
    change j'.hom.app d₁ (identitySimplex d₁, (X.map s₀).app d₁ a) =
      j.hom.app d₁ ((stdSimplex.map k).app d₁ (identitySimplex d₁), a) at h
    have heq : e ≫ markedHorizontalDiagonalDescUnderlying (H X) (Z := sharp.obj ((coend (F X)).obj))
        (sharpReplacementFamily X) = c ≫ j.hom := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      change j'.hom.app d₁ (identitySimplex d₁, SSet.yonedaEquiv (X := ΔX X) e) =
        j.hom.app d₁ (SSet.yonedaEquiv c)
      rw [← ha]
      change _ = j.hom.app d₁ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _))
      rw [Equiv.apply_symm_apply]
      exact h
    exact heq.symm ▸ j.map_mem hc

/-- Mixed realization with flat weights is exactly the ordinary
diagonal with the outer degeneracy edges marked. -/
def mixedFlatRealizationDiagonalIso :
    (mixedMarkedRealization (stdSimplex ⋙ flat)).obj X ≅ flatWeightedDiagonal X := by
  refine ⟨flatDiagonalCocone X, flatDiagonalCoconeInv X, ?_, ?_⟩
  · apply coend.hom_ext (F := F X)
    intro q
    change coend.ι (F X) q ≫ flatDiagonalCocone X ≫ flatDiagonalCoconeInv X = coend.ι (F X) q ≫ 𝟙 (coend (F X))
    rw [← Category.assoc, flatDiagonalCocone, coend.ι_desc, Category.comp_id]
    apply MarkedSSet.hom_ext
    have h := markedHorizontalDiagonalCell_desc (H X) (sharpReplacementFamily X) q
    have h' := congrArg MarkedSSet.Hom.hom h
    exact h'
  · apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    let t := flatDiagonalCell X d.unop
    let f := flatDiagonalCocone X
    have ht := coend.ι_desc (F := F X) (flatDiagonalCell X) (fun {_ _} k ↦ flatDiagonalCell_dinatural X k) d.unop
    have h : f.hom.app d ((coend.ι (F X) d.unop).hom.app d (identitySimplex d, a)) =
      t.hom.app d (identitySimplex d, a) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom ht) d) _
    change f.hom.app d ((coend.ι (F X) d.unop).hom.app d (identitySimplex d, a)) = a
    refine h.trans ?_
    change (X.map (stdSimplex.objEquiv (identitySimplex d)).op).app d a = a
    rw [show stdSimplex.objEquiv (identitySimplex d) = 𝟙 _ from Equiv.apply_symm_apply _ _,
      op_id, X.map_id]
    rfl

end

end HigherToposTheory.MarkedSSet
