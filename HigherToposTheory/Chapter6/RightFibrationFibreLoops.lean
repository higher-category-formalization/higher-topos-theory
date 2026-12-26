module

public import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
import all HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import HigherToposTheory.Chapter2.CartesianFiberSequences
import all HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Endomorphisms in the fibre of a right fibration

Let `q : E ⟶ C` be a right fibration and `p` a point of the fibre over `t`. The endomorphisms of `p`
in the fibre act on the morphisms `p ⟶ e` in the homotopy category of `E`.

- `bijective_comp_of_isFinal`: if `q e` is final, then the action is simply transitive.
- `exists_fibre_comp_eq`: two morphisms with the same image in `C` differ by the action.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {E C : SSet.{u}} [E.Quasicategory] [C.Quasicategory] {q : E ⟶ C} {e : E _⦋0⦌} {t : C _⦋0⦌}

omit [E.Quasicategory] [C.Quasicategory] in
private theorem trivialKanFibrations_overcategory (hq : IsRightFibration q)
    (he : IsFinal C (q.app (op ⦋0⦌) e)) :
    trivialKanFibrations (simplicialOvercategoryProjection
      (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ≫ q) := by
  have h₁ := trivialKanFibrations_pointOvercategoryPostcomp hq
    (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
  have h₂ := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 he
  rw [← SSet.const_comp] at h₂
  have h := trivialKanFibrations.comp_mem _ _ h₁ h₂
  rwa [simplicialOvercategoryPostcomp_projection] at h

variable (q e t) in
/-- The fibre of the slice. -/
private abbrev sliceFibre : SSet.{u} :=
  pullback (simplicialOvercategoryProjection (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ≫ q)
    (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)

variable (q e t) in
private def sliceFibreToFibre :
    sliceFibre q e t ⟶ pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryProjection _) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

omit [E.Quasicategory] [C.Quasicategory] in
private theorem homotopyCategory_sliceFibre (hq : IsRightFibration q)
    (he : IsFinal C (q.app (op ⦋0⦌) e)) (w w' : (sliceFibre q e t) _⦋0⦌) :
    Nonempty (Edge w w') ∧ ∀ a b : Edge w w', homMk a = homMk b := by
  have h : trivialKanFibrations (pullback.snd _ _ : sliceFibre q e t ⟶ Δ[0]) :=
    trivialKanFibrations.pullback_snd _ _ (trivialKanFibrations_overcategory hq he)
  have hw : IsFinal _ w' := (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _ h w').2 (by
    intro n f _
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  have : Fibration (pullback.snd _ _ : sliceFibre q e t ⟶ Δ[0]) :=
    fibration_of_trivialKanFibrations h
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (sliceFibre q e t).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _ : sliceFibre q e t ⟶ Δ[0])
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal hw
  obtain ⟨a, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk w))
  exact ⟨⟨a⟩, fun a b ↦ T.hom_ext _ _⟩

/-- The point of the fibre given by an arrow. -/
private def fibrePoint {y : E _⦋0⦌} (hy : q.app (op ⦋0⦌) y = t) (f : Edge y e) :
    (Δ[0] : SSet.{u}) ⟶ sliceFibre q e t :=
  pullback.lift (SSet.const (overcategoryVertex f)) (𝟙 _) (by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp,
      simplicialOvercategoryProjection_overcategoryVertex, hy, Category.id_comp])

private theorem homMk_map_ofEq_congr {R D : SSet.{u}} {r : R ⟶ D} {v v' : R _⦋0⦌}
    {e e' : Edge v v'} (h : homMk e = homMk e') {d d' : D _⦋0⦌} (hv : r.app (op ⦋0⦌) v = d)
    (hv' : r.app (op ⦋0⦌) v' = d') :
    homMk ((e.map r).ofEq hv hv') = homMk ((e'.map r).ofEq hv hv') := by
  subst hv hv'
  exact congrArg (mapHomotopyCategory r).map h

omit [C.Quasicategory] in
private theorem exists_edge_sliceFibre
    {p : (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hp : q.app (op ⦋0⦌) ((pullback.fst q _).app (op ⦋0⦌) p) = t)
    {f : Edge ((pullback.fst q _).app (op ⦋0⦌) p) e}
    (o : Edge ((pullback.fst q _).app (op ⦋0⦌) p) e) (c : Edge p p)
    (hc : homMk (c.map (pullback.fst q _)) ≫ homMk o = homMk f) :
    ∃ ω : Edge (SSet.yonedaEquiv (fibrePoint hp f)) (SSet.yonedaEquiv (fibrePoint hp o)),
      (ω.map (sliceFibreToFibre q e t)).edge = c.edge := by
  obtain ⟨s⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hc
  obtain ⟨ε, hε⟩ := exists_edge_overcategoryVertex_of_compStruct s
  let P := simplicialOvercategoryProjection (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
  have hε' : SSet.yonedaEquiv.symm ε.edge ≫ P =
      SSet.yonedaEquiv.symm c.edge ≫ pullback.fst q _ := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ hε
  let w : (Δ[1] : SSet.{u}) ⟶ sliceFibre q e t :=
    pullback.lift (SSet.yonedaEquiv.symm ε.edge) (stdSimplex.isTerminalObj₀.from _) (by
      rw [← Category.assoc, hε', Category.assoc, pullback.condition, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd _ _)])
  have hw : w ≫ sliceFibreToFibre q e t = SSet.yonedaEquiv.symm c.edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, sliceFibreToFibre, pullback.lift_fst, pullback.lift_fst_assoc, hε']
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨Edge.mk (SSet.yonedaEquiv w) ?_ ?_, ?_⟩
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    rw [Category.assoc, pullback.lift_fst, fibrePoint, pullback.lift_fst,
      ε.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    rw [Category.assoc, pullback.lift_fst, fibrePoint, pullback.lift_fst,
      ε.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · change (sliceFibreToFibre q e t).app (op ⦋1⦌) (SSet.yonedaEquiv w) = _
    rw [← SSet.yonedaEquiv_comp, hw, Equiv.apply_symm_apply]

omit [C.Quasicategory] in
/-- **Morphisms to an object over a final object.** Let `q : E ⟶ C` be a right fibration and `e` an
object of `E` such that `q e` is final. Let `o : y ⟶ e` be a morphism, where `y` is a point of the
fibre of `q` over `t`. Every morphism `y ⟶ e` is the composition of an endomorphism of `y` in the
fibre with `o`, and this endomorphism is unique. -/
theorem bijective_comp_of_isFinal (hq : IsRightFibration q) (he : IsFinal C (q.app (op ⦋0⦌) e))
    (p : (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (o : Edge ((pullback.fst q _).app (op ⦋0⦌) p) e) :
    Function.Bijective fun φ : HomotopyCategory.mk p ⟶ HomotopyCategory.mk p ↦
      (mapHomotopyCategory (pullback.fst q _)).map φ ≫ homMk o := by
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations q
      ((isRightFibration_iff_rightFibrations q).1 hq) _
  have hp : q.app (op ⦋0⦌) ((pullback.fst q _).app (op ⦋0⦌) p) = t := by
    refine (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q)
      (g := (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C))) (op ⦋0⦌)) p).trans ?_
    simp
  have hpt (f : Edge ((pullback.fst q _).app (op ⦋0⦌) p) e) :
      (sliceFibreToFibre q e t).app (op ⦋0⦌) (SSet.yonedaEquiv (fibrePoint hp f)) = p := by
    rw [← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, sliceFibreToFibre, pullback.lift_fst, fibrePoint,
        pullback.lift_fst_assoc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_zero]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let P := simplicialOvercategoryProjection (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
  have hfst (f : Edge ((pullback.fst q _).app (op ⦋0⦌) p) e) :
      (pullback.fst (P ≫ q) (SSet.const t)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (fibrePoint hp f)) = overcategoryVertex f := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _)
  constructor
  · intro φ ψ h
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom
      (homMk (Edge.map a (pullback.fst q (SSet.const t))) ≫ homMk o)
    obtain ⟨ω, hω⟩ := exists_edge_sliceFibre hp o a hf.symm
    obtain ⟨ω', hω'⟩ := exists_edge_sliceFibre hp o b (h.symm.trans hf.symm)
    have h₁ := congrArg (mapHomotopyCategory (sliceFibreToFibre q e t)).map
      ((homotopyCategory_sliceFibre hq he _ _).2 ω ω')
    have h₂ := homMk_map_ofEq_congr (r := sliceFibreToFibre q e t)
      ((homotopyCategory_sliceFibre hq he _ _).2 ω ω') (hpt f) (hpt o)
    exact (congrArg homMk (Edge.ext hω.symm)).trans (h₂.trans (congrArg homMk (Edge.ext hω')))
  · intro g
    obtain ⟨h, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    obtain ⟨⟨ω⟩, -⟩ := homotopyCategory_sliceFibre hq he (SSet.yonedaEquiv (fibrePoint hp h))
      (SSet.yonedaEquiv (fibrePoint hp o))
    let γ : Edge p p := (ω.map (sliceFibreToFibre q e t)).ofEq (hpt h) (hpt o)
    refine ⟨homMk γ, ?_⟩
    let ε : Edge (overcategoryVertex h) (overcategoryVertex o) :=
      (ω.map (pullback.fst _ _)).ofEq (hfst h) (hfst o)
    refine Eq.trans (congrArg (· ≫ homMk o) ?_) (sliceSourceHom_comp_homMk (homMk ε))
    refine (sliceSourceHom_homMk (e := ε) (e' := γ.map (pullback.fst q (SSet.const t))) ?_).symm
    have hc : sliceFibreToFibre q e t ≫ pullback.fst q _ = pullback.fst _ _ ≫ P :=
      pullback.lift_fst _ _ _
    exact (ConcreteCategory.congr_hom (congr_app hc (op ⦋1⦌)) ω.edge).symm

omit [E.Quasicategory] in
/-- **Morphisms with the same image.** Let `q : E ⟶ C` be a right fibration and `p` a point of its
fibre over `t`. Two morphisms `h h' : p ⟶ e` of `E` with the same image in the homotopy category of
`C` differ by an endomorphism of `p` in the fibre. -/
theorem exists_fibre_comp_eq [InnerFibration q] (hq : IsRightFibration q)
    (p : (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (h h' : Edge ((pullback.fst q _).app (op ⦋0⦌) p) e)
    (H : homMk (h.map q) = homMk (h'.map q)) :
    ∃ φ : HomotopyCategory.mk p ⟶ HomotopyCategory.mk p,
      (mapHomotopyCategory (pullback.fst q _)).map φ ≫ homMk h = homMk h' := by
  have hc : IsCartesianEdge q (SSet.yonedaEquiv.symm h.edge) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq).2 _
  obtain ⟨φ, hφ, hφ'⟩ := hc.exists_edge_factorization h' (.id _)
    (by rw [HomotopyCategory.homMk_id, Category.id_comp, H])
  let w : (Δ[1] : SSet.{u}) ⟶ pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) :=
    pullback.lift (SSet.yonedaEquiv.symm φ.edge) (stdSimplex.isTerminalObj₀.from _) (by
      have hp : q.app (op ⦋0⦌) ((pullback.fst q _).app (op ⦋0⦌) p) = t := by
        refine (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q)
          (g := (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C))) (op ⦋0⦌)) p).trans ?_
        simp
      rw [SSet.comp_const, SSet.yonedaEquiv_symm_comp]
      refine (congrArg (fun e ↦ SSet.yonedaEquiv.symm (Edge.edge e)) hφ').trans ?_
      rw [hp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SimplicialHomotopyGroup.yonedaEquiv_const_edge, Edge.id_edge])
  have hw (i : Fin 2) (hi : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm φ.edge =
      SSet.const ((pullback.fst q _).app (op ⦋0⦌) p)) :
      (pullback q (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).δ i (SSet.yonedaEquiv w) = p := by
    refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    rw [← Equiv.eq_symm_apply]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, hi, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero]
  let ψ : Edge p p := Edge.mk (SSet.yonedaEquiv w)
    (hw 1 (by rw [φ.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]))
    (hw 0 (by rw [φ.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]))
  refine ⟨homMk ψ, ?_⟩
  refine Eq.trans (congrArg (fun k ↦ homMk k ≫ homMk h) (Edge.ext ?_)) hφ
  change (pullback.fst q _).app (op ⦋1⦌) (SSet.yonedaEquiv w) = _
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  exact SSet.yonedaEquiv.apply_symm_apply _

end

end HigherToposTheory
