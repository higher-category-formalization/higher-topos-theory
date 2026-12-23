module

public import HigherToposTheory.Chapter3.SharpMappingTransfiniteComparison
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Preorder

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Order SSet

universe u v w w'

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type v} [Category.{w'} C] {S : SSet.{u}}
  {L R : C ⥤ MarkedSSetOver S} (a : L ⟶ R)

private abbrev Good (X : C) := IsCartesianEquivalence (a.app X)

private theorem good_iso {X Y : C} (e : X ≅ Y) (h : Good a X) : Good a Y := by
  let W := cartesianEquivalences S
  exact W.of_precomp _ _ (isCartesianEquivalence_of_isIso (L.map e.hom))
    ((a.naturality e.hom).symm ▸ W.comp_mem _ _ h (isCartesianEquivalence_of_isIso (R.map e.hom)))

variable [PreservesColimitsOfSize.{w, w} L] [PreservesColimitsOfSize.{w, w} R]
  [PreservesFiniteColimits L] [PreservesFiniteColimits R]
  {P : MorphismProperty C} [P.IsStableUnderCoproducts.{w}]
  (hL : ∀ {X Y : C} (f : X ⟶ Y), P f → cofibrationsOver S (L.map f))
  (hR : ∀ {X Y : C} (f : X ⟶ Y), P f → cofibrationsOver S (R.map f))

variable {α : Type*} {A B : α → C} {g : ∀ i, A i ⟶ B i}
  (hg : ∀ i : α, P (g i))
  (hA : ∀ i : α, IsCartesianEquivalence (a.app (A i)))
  (hB : ∀ i : α, IsCartesianEquivalence (a.app (B i)))

omit [PreservesColimitsOfSize.{w, w} L] [PreservesColimitsOfSize.{w, w} R]
  [PreservesFiniteColimits L] [PreservesFiniteColimits R] in
include hg in
private theorem attachCells_mem [P.IsStableUnderCobaseChange] {X Y : C} {f : X ⟶ Y} (c : AttachCells.{w} g f) : P f :=
  (pushouts_le_iff.2 (coproducts_le_iff.2 (by rintro _ _ _ ⟨i⟩; exact hg i))) _ c.pushouts_coproducts

include hg hA hB hL hR in
private theorem good_attachCells {X Y : C} {f : X ⟶ Y} (c : AttachCells.{w} g f) (hx : Good a X) :
    Good a Y := by
  have hm : P c.m := by
    apply P.coproducts_le
    rw [coproducts_iff]
    let g' : Discrete.functor (fun i ↦ A (c.π i)) ⟶ Discrete.functor (fun i ↦ B (c.π i)) :=
      Discrete.natTrans (fun ⟨i⟩ ↦ by exact g (c.π i))
    have h : c.m = c.isColimit₁.desc (Cocone.mk _ (g' ≫ c.cofan₂.ι)) :=
      c.isColimit₁.hom_ext (fun ⟨i⟩ ↦ by rw [IsColimit.fac]; exact c.hm i)
    rw [h]
    exact ⟨c.ι, ⟨_, _, _, _, c.isColimit₁, c.isColimit₂, g', fun ⟨i⟩ ↦ hg (c.π i)⟩⟩
  have good {I : Type w} {F : Discrete I ⥤ C} {D : Cocone F} (hc : IsColimit D)
      (hv : ∀ i, Good a (F.obj i)) : Good a D.pt :=
    isCartesianEquivalence_of_markedSliceDiscreteColimitComparison (Functor.whiskerLeft F a)
      (isColimitOfPreserves L hc) (isColimitOfPreserves R hc) (a.app D.pt)
      (fun i ↦ a.naturality (D.ι.app i)) hv
  have ha := good c.isColimit₁ (fun ⟨i⟩ ↦ hA (c.π i))
  have hb := good c.isColimit₂ (fun ⟨i⟩ ↦ hB (c.π i))
  exact isCartesianEquivalence_of_markedSlicePushoutComparison
    (c.isPushout.flip.map L) (c.isPushout.flip.map R) (hL _ hm) (hR _ hm)
    (a.app _) (a.app _) (a.app _) (a.app _)
    (a.naturality c.m) (a.naturality c.g₁) (a.naturality c.g₂) (a.naturality f) ha hb hx

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasLimitsOfSize.{w, w} SSet.{u}] [P.IsStableUnderCobaseChange]

include hg hA hB hL hR in
set_option maxHeartbeats 1000000 in
/-- Cartesian weak comparisons on the two endpoints of every basic cell
extend to the target of a relative cell complex with a weak comparison at
its starting object. -/
theorem isCartesianEquivalence_natTrans_of_relativeCellComplex {X Y : C} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun (_ : J) ↦ g) f) (hX : IsCartesianEquivalence (a.app X)) :
    IsCartesianEquivalence (a.app Y) := by
  let F := c.F
  let : F.IsWellOrderContinuous := c.isWellOrderContinuous
  have hcov {i j : J} (h : i ⋖ j) : P (F.map (homOfLE h.lt.le)) := by
    have e := h.succ_eq
    subst j
    exact attachCells_mem hg (c.attachCells i (not_isMax_of_lt h.lt))
  have hcol {I : Type w} [LinearOrder I] [WellFoundedLT I]
      (D : I ⥤ C) [D.IsWellOrderContinuous] {s : Cocone D} (hs : IsColimit s)
      (hm : ∀ {i j : I} (h : i ⋖ j), P (D.map (homOfLE h.lt.le)))
      (hw : ∀ i, Good a (D.obj i)) : Good a s.pt := by
    let : PreservesWellOrderContinuousOfShape I L := ⟨fun _ _ ↦ inferInstance⟩
    let : PreservesWellOrderContinuousOfShape I R := ⟨fun _ _ ↦ inferInstance⟩
    exact isCartesianEquivalence_of_markedSliceWellOrderedColimitComparison (Functor.whiskerLeft D a)
      (isColimitOfPreserves L hs) (isColimitOfPreserves R hs) (a.app s.pt)
      (fun i ↦ a.naturality (s.ι.app i)) (fun h ↦ hL _ (hm h)) (fun h ↦ hR _ (hm h)) hw
  apply hcol F c.isColimit hcov
  intro j
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact good_iso a c.isoBot.symm hX
  | succ j hj ih => exact good_attachCells a hL hR hg hA hB (c.attachCells j hj) ih
  | isSuccLimit j hj ih =>
    let e : Set.Iio j ≤i J := (Set.principalSegIio j : Set.Iio j ≤i J)
    let D : Set.Iio j ⥤ C := (Set.principalSegIio j).monotone.functor ⋙ F
    let : D.IsWellOrderContinuous := inferInstanceAs ((e.monotone.functor ⋙ F).IsWellOrderContinuous)
    let s : Cocone D := (Set.principalSegIio j).cocone F
    have hs : IsColimit s := F.isColimitOfIsWellOrderContinuous j hj
    have hm {x y : Set.Iio j} (h : x ⋖ y) : P (D.map (homOfLE h.lt.le)) := by
      have hxy : x.val ⋖ y.val := ((Set.principalSegIio j).apply_covBy_apply_iff).2 h
      change P (F.map (homOfLE hxy.lt.le))
      exact hcov hxy
    have hw (x : Set.Iio j) : Good a (D.obj x) := ih x.val x.property
    exact hcol (I := Set.Iio j) D (s := s) hs hm hw

end

end HigherToposTheory.MarkedSSet
