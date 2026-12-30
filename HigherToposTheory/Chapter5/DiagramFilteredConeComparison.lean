module

public import HigherToposTheory.Chapter5.FilteredFibrationalPullbacks
public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import Mathlib.CategoryTheory.WithTerminal.Basic
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-! The filtered comparison at the original apex of an ordinary cocone,
using the pointwise Kan cospan calculation of HTT 5.4.5.6. -/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory
namespace CompactDiagramComparison

noncomputable section

variable {J : Type u} [SmallCategory J]

/-- The given cocone of a diagram on the ordinary category with a new terminal object. -/
@[expose] def withTerminalCocone (F : WithTerminal J ⥤ SSet.{u}) :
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
@[expose] def withTerminalComparison (F : WithTerminal J ⥤ SSet.{u}) :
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

/-- The base model for the projective morphism classes. -/
abbrev simplicialGeometricModelCategory : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] simplicialGeometricModelCategory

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
@[expose] def gap (sq : CommSq a b f g) : P ⟶ pullback D.leftLeg D.rightLeg :=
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
theorem exists_anodyne (f : A ⟶ S) (g : B ⟶ S) :
    ∃ D : KanDiagramCospanReplacement f g, ∀ i,
      anodyneExtensions (D.leftUnit.app i) ∧ anodyneExtensions (D.rightUnit.app i) ∧
        anodyneExtensions (D.baseUnit.app i) := by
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
  }, fun i ↦ ⟨h₁ i, h₂ i, hη S i⟩⟩
  · rw [Category.assoc, hp]
    ext i : 2
    exact (η.naturality (f.app i)).symm
  · rw [Category.assoc, hq]
    ext i : 2
    exact (η.naturality (g.app i)).symm


end KanDiagramCospanReplacement
end Diagram

/-- Filtered colimits preserve these comparisons when the original square
at every stage is a Kan–Quillen homotopy pullback. -/
theorem withTerminalComparison_weakEquivalence_of_homotopyPullback [IsFiltered J]
    {P A B S : WithTerminal J ⥤ SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (sq : CommSq a b f g)
    (h : ∀ i, IsHomotopyPullback (sq.map ((evaluation (WithTerminal J) SSet.{u}).obj i)))
    (hA : simplicialGeometricWeakEquivalences (withTerminalComparison A))
    (hB : simplicialGeometricWeakEquivalences (withTerminalComparison B))
    (hS : simplicialGeometricWeakEquivalences (withTerminalComparison S)) :
    simplicialGeometricWeakEquivalences (withTerminalComparison P) := by
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne f g
  have hD (i : WithTerminal J) : simplicialGeometricWeakEquivalences ((D.gap sq).app i) := by
    let R : FibrantCospanResolution (f.app i) (g.app i) :=
      { base := D.base.obj i
        left := D.left.obj i
        right := D.right.obj i
        f := D.leftLeg.app i
        g := D.rightLeg.app i
        k := D.baseUnit.app i
        i := D.leftUnit.app i
        j := D.rightUnit.app i
        i_f := NatTrans.congr_app D.left_comm i
        j_g := NatTrans.congr_app D.right_comm i
        fibrant_base := D.kan_base i
        fibration_f := D.fibration_left i
        fibration_g := D.fibration_right i
        weakEquivalence_k := (weakEquivalence_iff _).2 (D.weak_base i)
        weakEquivalence_i := (weakEquivalence_iff _).2 (D.weak_left i)
        weakEquivalence_j := (weakEquivalence_iff _).2 (D.weak_right i) }
    let ev := (evaluation (WithTerminal J) SSet.{u}).obj i
    let e := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
    have eq : (D.gap sq).app i ≫ e.isoPullback.hom = R.comparison (sq.map ev) := by
      apply pullback.hom_ext
      · rw [Category.assoc, e.isoPullback_hom_fst]
        exact (NatTrans.congr_app (pullback.lift_fst _ _ _) i).trans
          (R.comparison_fst (sq.map ev)).symm
      · rw [Category.assoc, e.isoPullback_hom_snd]
        exact (NatTrans.congr_app (pullback.lift_snd _ _ _) i).trans
          (R.comparison_snd (sq.map ev)).symm
    have hw := (isHomotopyPullback_iff (sq.map ev) R).1 (h i)
    have hcomp : WeakEquivalence ((D.gap sq).app i ≫ e.isoPullback.hom) := eq ▸ hw
    have hgap : WeakEquivalence ((D.gap sq).app i) :=
      weakEquivalence_of_postcomp ((D.gap sq).app i) e.isoPullback.hom
    exact (weakEquivalence_iff _).1 hgap
  apply (withTerminalComparison_weakEquivalence_iff (D.gap sq) hD).2
  exact withTerminalComparison_weakEquivalence_of_isPullback
    (IsPullback.of_hasPullback D.leftLeg D.rightLeg) D.kan_left D.kan_right
    D.kan_base D.fibration_left
    ((withTerminalComparison_weakEquivalence_iff D.leftUnit D.weak_left).1 hA)
    ((withTerminalComparison_weakEquivalence_iff D.rightUnit D.weak_right).1 hB)
    ((withTerminalComparison_weakEquivalence_iff D.baseUnit D.weak_base).1 hS)


end
end CompactDiagramComparison
end HigherToposTheory
