module

public import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import Mathlib.CategoryTheory.WithTerminal.Basic
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Filtered cones of homotopy pullbacks

This is the strict-diagram calculation from the independently reviewed
Book #937 stack (commit `02372b02f73a2cc8a8b231dffeba513293d7102c`).
It uses only the ordinary comparison and a pointwise fibrant replacement.
-/

@[expose] public noncomputable section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

namespace FilteredCone

variable {J : Type u} [SmallCategory J]

/-- The given cocone of a diagram on the ordinary category with a new terminal object. -/
def withTerminalCocone (F : WithTerminal J ⥤ SSet.{u}) :
    Cocone (WithTerminal.incl ⋙ F) where
  pt := F.obj WithTerminal.star
  ι :=
    { app j := F.map (WithTerminal.homFrom j)
      naturality i j f := by
        change F.map (WithTerminal.incl.map f) ≫ F.map (WithTerminal.homFrom j) =
          F.map (WithTerminal.homFrom i) ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        rfl }

/-- The actual colimit of the restriction mapped to the given apex. -/
def withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) :
    colimit (WithTerminal.incl ⋙ F) ⟶ F.obj WithTerminal.star :=
  colimit.desc _ (withTerminalCocone F)

@[reassoc (attr := simp)]
theorem ι_withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) (j : J) :
    colimit.ι (WithTerminal.incl ⋙ F) j ≫ withTerminalComparison F =
      F.map (WithTerminal.homFrom j) :=
  colimit.ι_desc _ _

/-- Naturality on the original cone legs, including the arrow at the apex. -/
@[reassoc]
theorem withTerminalComparison_naturality {F G : WithTerminal J ⥤ SSet.{u}} (η : F ⟶ G) :
    colimMap (Functor.whiskerLeft WithTerminal.incl η) ≫ withTerminalComparison G =
      withTerminalComparison F ≫ η.app WithTerminal.star := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, ι_withTerminalComparison, ι_withTerminalComparison_assoc]
  exact (η.naturality (WithTerminal.homFrom j)).symm

private theorem geometricWeakEquivalence_iff_of_comparison
    {A B A' B' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {i : A ⟶ A'} {j : B ⟶ B'} (h : i ≫ f' = f ≫ j)
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j) :
    simplicialGeometricWeakEquivalences f ↔ simplicialGeometricWeakEquivalences f' := by
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hi hj ⊢
  have e := congrArg toKanHomotopyCategory.map h
  simp only [Functor.map_comp] at e
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map j), ← e,
    isIso_comp_left_iff]

/-- The original comparison is a weak equivalence exactly when the comparison
of a pointwise weakly equivalent cone is. -/
theorem withTerminalComparison_weakEquivalence_iff [IsFiltered J]
    {F G : WithTerminal J ⥤ SSet.{u}} (η : F ⟶ G)
    (hη : ∀ j, simplicialGeometricWeakEquivalences (η.app j)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison F) ↔
      simplicialGeometricWeakEquivalences (withTerminalComparison G) :=
  geometricWeakEquivalence_iff_of_comparison (withTerminalComparison_naturality η)
    (simplicialGeometricWeakEquivalences_colimMap_of_filtered _
      (fun j ↦ hη (WithTerminal.of j))) (hη WithTerminal.star)

private theorem hasSimplicialHomotopyInverse_of_geometric {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (h : simplicialGeometricWeakEquivalences f) :
    HasSimplicialHomotopyInverse f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 h)

private theorem geometric_of_hasSimplicialHomotopyInverse {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (h : HasSimplicialHomotopyInverse f) :
    simplicialGeometricWeakEquivalences f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
    ((isIso_toKanHomotopyCategory_map_iff_of_kan f).2 h)

private theorem geometric_of_iso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    simplicialGeometricWeakEquivalences f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 inferInstance

/-- For a strict pullback of cone diagrams of Kan complexes along a pointwise
Kan fibration, the fourth comparison follows from the other three. -/
theorem withTerminalComparison_weakEquivalence_of_isPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (pb : IsPullback a b f g)
    (hA : ∀ j, (A.obj j).KanComplex) (hB : ∀ j, (B.obj j).KanComplex)
    (hS : ∀ j, (S.obj j).KanComplex) (hf : ∀ j, Fibration (f.app j))
    (hAc : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hBc : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hSc : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) := by
  let j := WithTerminal.star (C := J)
  let R := (Functor.whiskeringLeft J (WithTerminal J) SSet.{u}).obj WithTerminal.incl
  let pb₀ := isPullback_colimMap_of_filtered (pb.map R)
  let pb₁ := pb.map ((evaluation (WithTerminal J) SSet.{u}).obj j)
  let f₀ := colimMap (R.map f)
  let g₀ := colimMap (R.map g)
  let f₁ := f.app j
  let g₁ := g.app j
  have hfc : f₀ ≫ withTerminalComparison S = withTerminalComparison A ≫ f₁ :=
    withTerminalComparison_naturality f
  have hgc : g₀ ≫ withTerminalComparison S = withTerminalComparison B ≫ g₁ :=
    withTerminalComparison_naturality g
  let m := pullback.map f₀ g₀ f₁ g₁ (withTerminalComparison A) (withTerminalComparison B)
    (withTerminalComparison S) hfc hgc
  have hm : pb₀.isoPullback.hom ≫ m = withTerminalComparison P ≫ pb₁.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [m, Category.assoc, pullback.map, pullback.lift_fst]
      rw [← Category.assoc pb₀.isoPullback.hom,
        show pb₀.isoPullback.hom ≫ pullback.fst f₀ g₀ = colimMap (R.map a) from
          pb₀.isoPullback_hom_fst,
        show pb₁.isoPullback.hom ≫ pullback.fst f₁ g₁ = a.app j from pb₁.isoPullback_hom_fst]
      exact withTerminalComparison_naturality a
    · simp only [m, Category.assoc, pullback.map, pullback.lift_snd]
      rw [← Category.assoc pb₀.isoPullback.hom,
        show pb₀.isoPullback.hom ≫ pullback.snd f₀ g₀ = colimMap (R.map b) from
          pb₀.isoPullback_hom_snd,
        show pb₁.isoPullback.hom ≫ pullback.snd f₁ g₁ = b.app j from pb₁.isoPullback_hom_snd]
      exact withTerminalComparison_naturality b
  let := hA j
  let := hB j
  let := hS j
  let hA₀ : (colimit (WithTerminal.incl ⋙ A)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun i ↦ hA (.of i))
  let : (colimit (R.obj A)).KanComplex := hA₀
  let hB₀ : (colimit (WithTerminal.incl ⋙ B)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun i ↦ hB (.of i))
  let : (colimit (R.obj B)).KanComplex := hB₀
  let hS₀ : (colimit (WithTerminal.incl ⋙ S)).KanComplex :=
    kanComplex_colimit_of_filtered _ (fun i ↦ hS (.of i))
  let : (colimit (R.obj S)).KanComplex := hS₀
  let : Fibration f₀ := SSet.fibration_colimMap_of_filtered _ (fun i ↦ hf (.of i))
  let : Fibration f₁ := hf j
  let : Fibration (pullback.snd f₀ g₀) := kanFibration_pullback_snd f₀ g₀
  let : Fibration (pullback.snd f₁ g₁) := kanFibration_pullback_snd f₁ g₁
  let : (pullback f₀ g₀).KanComplex := isFibrant_of_fibration (pullback.snd f₀ g₀)
  let : (pullback f₁ g₁).KanComplex := isFibrant_of_fibration (pullback.snd f₁ g₁)
  apply (geometricWeakEquivalence_iff_of_comparison hm
    (geometric_of_iso pb₀.isoPullback.hom) (geometric_of_iso pb₁.isoPullback.hom)).2
  apply geometric_of_hasSimplicialHomotopyInverse
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (withTerminalComparison B) (withTerminalComparison A) (withTerminalComparison S)
    hgc.symm hfc.symm
    (hasSimplicialHomotopyInverse_of_geometric _ hBc)
    (hasSimplicialHomotopyInverse_of_geometric _ hAc)
    (hasSimplicialHomotopyInverse_of_geometric _ hSc)

section Diagram

variable {I : Type u} [SmallCategory I]
variable {P A B S : I ⥤ SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A weakly equivalent cospan of diagrams whose base is pointwise Kan and whose
legs are pointwise Kan fibrations. These are the fibrancy conditions for the
projective calculation of the homotopy pullback. -/
structure KanDiagramCospanReplacement (f : A ⟶ S) (g : B ⟶ S) where
  left : I ⥤ SSet.{u}
  right : I ⥤ SSet.{u}
  base : I ⥤ SSet.{u}
  leftLeg : left ⟶ base
  rightLeg : right ⟶ base
  leftUnit : A ⟶ left
  rightUnit : B ⟶ right
  baseUnit : S ⟶ base
  left_comm : leftUnit ≫ leftLeg = f ≫ baseUnit
  right_comm : rightUnit ≫ rightLeg = g ≫ baseUnit
  kan_base : ∀ i, (base.obj i).KanComplex
  fibration_left : ∀ i, Fibration (leftLeg.app i)
  fibration_right : ∀ i, Fibration (rightLeg.app i)
  weak_left : ∀ i, simplicialGeometricWeakEquivalences (leftUnit.app i)
  weak_right : ∀ i, simplicialGeometricWeakEquivalences (rightUnit.app i)
  weak_base : ∀ i, simplicialGeometricWeakEquivalences (baseUnit.app i)

namespace KanDiagramCospanReplacement

variable (D : KanDiagramCospanReplacement f g)

/-- The original square's induced map into the actual strict pullback of the
replacement cospan, as a map of diagrams. -/
def gap (sq : CommSq a b f g) : P ⟶ pullback D.leftLeg D.rightLeg :=
  pullback.lift (a ≫ D.leftUnit) (b ≫ D.rightUnit)
    (by simp only [Category.assoc, D.left_comm, D.right_comm]; rw [← Category.assoc, sq.w, Category.assoc])

theorem kan_left (i : I) : (D.left.obj i).KanComplex := by
  let := D.kan_base i
  let := D.fibration_left i
  exact isFibrant_of_fibration (D.leftLeg.app i)

theorem kan_right (i : I) : (D.right.obj i).KanComplex := by
  let := D.kan_base i
  let := D.fibration_right i
  exact isFibrant_of_fibration (D.rightLeg.app i)

/-- A coherent replacement exists, with anodyne units at all three corners. -/
private theorem nonempty (f : A ⟶ S) (g : B ⟶ S) :
    Nonempty (KanDiagramCospanReplacement f g) := by
  let K := filteredColimitKanReplacement.{u}
  let η := filteredColimitKanReplacementUnit.{u}
  have hK (F : I ⥤ SSet.{u}) (i : I) : ((F ⋙ K).obj i).KanComplex :=
    kanComplex_filteredColimitKanReplacement (F.obj i)
  obtain ⟨A', a', p, hp, hA⟩ :=
    exists_compatibleKanFibrationReplacement (Functor.whiskerRight f K) (hK A) (hK S)
  obtain ⟨B', b', q, hq, hB⟩ :=
    exists_compatibleKanFibrationReplacement (Functor.whiskerRight g K) (hK B) (hK S)
  have hη (F : I ⥤ SSet.{u}) (i : I) :
      anodyneExtensions ((Functor.whiskerLeft F η).app i) :=
    anodyneExtensions_filteredColimitKanReplacementUnit (F.obj i)
  have h₁ (i : I) : anodyneExtensions ((Functor.whiskerLeft A η ≫ a').app i) :=
    anodyneExtensions.comp_mem _ _ (hη A i) (hA i).2.1
  have h₂ (i : I) : anodyneExtensions ((Functor.whiskerLeft B η ≫ b').app i) :=
    anodyneExtensions.comp_mem _ _ (hη B i) (hB i).2.1
  refine ⟨{
    left := A'
    right := B'
    base := S ⋙ K
    leftLeg := p
    rightLeg := q
    leftUnit := Functor.whiskerLeft A η ≫ a'
    rightUnit := Functor.whiskerLeft B η ≫ b'
    baseUnit := Functor.whiskerLeft S η
    left_comm := ?_
    right_comm := ?_
    kan_base := hK S
    fibration_left := fun i ↦ (hA i).2.2.2
    fibration_right := fun i ↦ (hB i).2.2.2
    weak_left := fun i ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions (h₁ i)
    weak_right := fun i ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions (h₂ i)
    weak_base := fun i ↦ simplicialGeometricWeakEquivalences_of_anodyneExtensions (hη S i)
  }⟩
  · rw [Category.assoc, hp]
    ext i : 2
    exact (η.naturality (f.app i)).symm
  · rw [Category.assoc, hq]
    ext i : 2
    exact (η.naturality (g.app i)).symm

end KanDiagramCospanReplacement

end Diagram

section Comparison

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- A square compared on its given legs to a pullback of Kan complexes
along a fibration. The comparisons go from the Kan complexes to the given square. -/
structure KanPullbackComparison where
  apex : SSet.{u}
  left : SSet.{u}
  right : SSet.{u}
  base : SSet.{u}
  fst : apex ⟶ left
  snd : apex ⟶ right
  leftLeg : left ⟶ base
  rightLeg : right ⟶ base
  isPullback : IsPullback fst snd leftLeg rightLeg
  kanLeft : left.KanComplex
  kanRight : right.KanComplex
  kanBase : base.KanComplex
  fibration : Fibration leftLeg
  toApex : apex ⟶ P
  toLeft : left ⟶ A
  toRight : right ⟶ B
  toBase : base ⟶ S
  fst_comm : fst ≫ toLeft = toApex ≫ a
  snd_comm : snd ≫ toRight = toApex ≫ b
  left_comm : leftLeg ≫ toBase = toLeft ≫ f
  right_comm : rightLeg ≫ toBase = toRight ≫ g
  weakApex : simplicialGeometricWeakEquivalences toApex
  weakLeft : simplicialGeometricWeakEquivalences toLeft
  weakRight : simplicialGeometricWeakEquivalences toRight
  weakBase : simplicialGeometricWeakEquivalences toBase

end Comparison

/-- Filtered colimits preserve the pullback tests on the given comparison
maps when each stage square is compared to a pullback along a Kan fibration. -/
theorem withTerminalComparison_weakEquivalence_of_homotopyPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (sq : CommSq a b f g)
    (hSq : ∀ i, Nonempty (KanPullbackComparison (a := a.app i) (b := b.app i)
      (f := f.app i) (g := g.app i)))
    (hA : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hB : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hS : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) := by
  obtain ⟨D⟩ := KanDiagramCospanReplacement.nonempty f g
  have hD (i : WithTerminal J) : simplicialGeometricWeakEquivalences ((D.gap sq).app i) := by
    obtain ⟨R⟩ := hSq i
    let ev := (evaluation (WithTerminal J) SSet.{u}).obj i
    let Q := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
    let x := R.toLeft ≫ D.leftUnit.app i
    let y := R.toRight ≫ D.rightUnit.app i
    let z := R.toBase ≫ D.baseUnit.app i
    have hx : x ≫ D.leftLeg.app i = R.leftLeg ≫ z := by
      dsimp only [x, z]
      rw [Category.assoc, ← NatTrans.comp_app, D.left_comm, NatTrans.comp_app,
        ← Category.assoc, ← R.left_comm, Category.assoc]
    have hy : y ≫ D.rightLeg.app i = R.rightLeg ≫ z := by
      dsimp only [y, z]
      rw [Category.assoc, ← NatTrans.comp_app, D.right_comm, NatTrans.comp_app,
        ← Category.assoc, ← R.right_comm, Category.assoc]
    let m := pullback.map _ _ _ _ x y z hx.symm hy.symm
    have hm : R.isPullback.isoPullback.hom ≫ m =
        R.toApex ≫ ((D.gap sq).app i ≫ Q.isoPullback.hom) := by
      apply pullback.hom_ext
      · have hQ : Q.isoPullback.hom ≫ pullback.fst (D.leftLeg.app i) (D.rightLeg.app i) =
            (pullback.fst D.leftLeg D.rightLeg).app i := Q.isoPullback_hom_fst
        have e : (D.gap sq).app i ≫ (pullback.fst D.leftLeg D.rightLeg).app i =
            a.app i ≫ D.leftUnit.app i :=
          NatTrans.congr_app (show D.gap sq ≫ pullback.fst D.leftLeg D.rightLeg =
            a ≫ D.leftUnit from pullback.lift_fst ..) i
        simp only [m, Category.assoc, pullback.map, pullback.lift_fst,
          R.isPullback.isoPullback_hom_fst_assoc, hQ, e, x]
        simpa only [Category.assoc] using congrArg (· ≫ D.leftUnit.app i) R.fst_comm
      · have hQ : Q.isoPullback.hom ≫ pullback.snd (D.leftLeg.app i) (D.rightLeg.app i) =
            (pullback.snd D.leftLeg D.rightLeg).app i := Q.isoPullback_hom_snd
        have e : (D.gap sq).app i ≫ (pullback.snd D.leftLeg D.rightLeg).app i =
            b.app i ≫ D.rightUnit.app i :=
          NatTrans.congr_app (show D.gap sq ≫ pullback.snd D.leftLeg D.rightLeg =
            b ≫ D.rightUnit from pullback.lift_snd ..) i
        simp only [m, Category.assoc, pullback.map, pullback.lift_snd,
          R.isPullback.isoPullback_hom_snd_assoc, hQ, e, y]
        simpa only [Category.assoc] using congrArg (· ≫ D.rightUnit.app i) R.snd_comm
    let W := simplicialGeometricWeakEquivalences.{u}
    let : W.HasTwoOutOfThreeProperty := by
      change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    let : R.left.KanComplex := R.kanLeft
    let : R.right.KanComplex := R.kanRight
    let : R.base.KanComplex := R.kanBase
    let : Fibration R.leftLeg := R.fibration
    let := D.kan_left i
    let := D.kan_right i
    let := D.kan_base i
    let := D.fibration_left i
    let := kanFibration_pullback_snd R.leftLeg R.rightLeg
    let := kanFibration_pullback_snd (D.leftLeg.app i) (D.rightLeg.app i)
    let := isFibrant_of_fibration (pullback.snd R.leftLeg R.rightLeg)
    let := isFibrant_of_fibration (pullback.snd (D.leftLeg.app i) (D.rightLeg.app i))
    have hw : W m := geometric_of_hasSimplicialHomotopyInverse _
      (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans y x z hy hx
        (hasSimplicialHomotopyInverse_of_geometric y (W.comp_mem _ _ R.weakRight (D.weak_right i)))
        (hasSimplicialHomotopyInverse_of_geometric x (W.comp_mem _ _ R.weakLeft (D.weak_left i)))
        (hasSimplicialHomotopyInverse_of_geometric z (W.comp_mem _ _ R.weakBase (D.weak_base i))))
    have h := W.comp_mem _ _ (geometric_of_iso R.isPullback.isoPullback.hom) hw
    rw [hm] at h
    exact (W.postcomp_iff _ _ (geometric_of_iso Q.isoPullback.hom)).1
      ((W.precomp_iff _ _ R.weakApex).1 h)
  apply (withTerminalComparison_weakEquivalence_iff (D.gap sq) hD).2
  exact withTerminalComparison_weakEquivalence_of_isPullback
    (IsPullback.of_hasPullback D.leftLeg D.rightLeg) D.kan_left D.kan_right
    D.kan_base D.fibration_left
    ((withTerminalComparison_weakEquivalence_iff D.leftUnit D.weak_left).1 hA)
    ((withTerminalComparison_weakEquivalence_iff D.rightUnit D.weak_right).1 hB)
    ((withTerminalComparison_weakEquivalence_iff D.baseUnit D.weak_base).1 hS)

end FilteredCone

end HigherToposTheory
