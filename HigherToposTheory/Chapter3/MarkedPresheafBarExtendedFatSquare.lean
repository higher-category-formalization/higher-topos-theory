module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatComparisonRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshExcision
public import HigherToposTheory.Chapter3.MarkedProjectiveHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatComparisonRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)

/-- The original relative fat bar relabel with the label-slice
composition identity. -/
def relativeExtendedFatLabelMap {A B : Over D} (p : A ⟶ B) :
    relativeExtendedFatBar A.hom F ⟶ relativeExtendedFatBar B.hom F :=
  eqToHom (congrArg (fun i ↦ relativeExtendedFatBar i F) (Over.w p).symm) ≫
    relativeExtendedFatBarRelabel B.hom p.left F

private def relativeFatEvaluationComparison (x : D) {A : SmallSimplicialCategory.{u}} (a : A ⟶ D) :
    (evaluate x).obj (relativeExtendedFatBar a F) ⟶ (relativeTotalFreshMixedMarkedNerve F x).obj (Over.mk a) :=
  (markedExtendedFatRelativeFreshIso a F x).hom ≫ (relativeFreshMixedMarkedNerveLabelIso a F x).hom

private instance (x : D) {A : SmallSimplicialCategory.{u}} (a : A ⟶ D) :
    IsIso (relativeFatEvaluationComparison F x a) := by
  dsimp only [relativeFatEvaluationComparison]
  infer_instance

private theorem relativeFatEvaluationComparison_naturalityAux (x : D) {A B : SmallSimplicialCategory.{u}}
    (a : A ⟶ D) (b : B ⟶ D) (j : A ⟶ B) (w : j ≫ b = a) :
    (evaluate x).map (relativeExtendedFatLabelMap F (Over.homMk j w : Over.mk a ⟶ Over.mk b)) ≫
      relativeFatEvaluationComparison F x b =
    relativeFatEvaluationComparison F x a ≫
      (relativeTotalFreshMixedMarkedNerve F x).map (Over.homMk j w : Over.mk a ⟶ Over.mk b) := by
  subst a
  let E := evaluate x
  let α := (markedExtendedFatRelativeFreshIso b F x).hom
  let α' := (markedExtendedFatRelativeFreshIso (j ≫ b) F x).hom
  let β := (relativeFreshMixedMarkedNerveLabelIso b F x).hom
  let β' := (relativeFreshMixedMarkedNerveLabelIso (j ≫ b) F x).hom
  let p : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
  let r := relativeExtendedFatBarRelabel b j F
  let s := relativeFreshMixedMarkedNerveRelabel b j F x
  let t := (relativeTotalFreshMixedMarkedNerve F x).map p
  have hr : relativeExtendedFatLabelMap F p = r := Category.id_comp r
  have hnα : E.map r ≫ α = α' ≫ s := markedExtendedFatRelativeFreshIso_relabel b j F x
  have hnβ : s ≫ β = β' ≫ t := relativeFreshMixedMarkedNerveLabelIso_relabel b j F x
  change E.map (relativeExtendedFatLabelMap F p) ≫ (α ≫ β) = (α' ≫ β') ≫ t
  calc
    E.map (relativeExtendedFatLabelMap F p) ≫ (α ≫ β) = E.map r ≫ (α ≫ β) :=
      congrArg (fun z ↦ E.map z ≫ (α ≫ β)) hr
    _ = (α' ≫ s) ≫ β := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) hnα)
    _ = (α' ≫ β') ≫ t :=
      (Category.assoc _ _ _).trans ((congrArg (α' ≫ ·) hnβ).trans (Category.assoc _ _ _).symm)

private theorem relativeFatEvaluationComparison_naturality (x : D) {A B : SmallSimplicialCategory.{u}}
    {a : A ⟶ D} {b : B ⟶ D} (p : Over.mk a ⟶ Over.mk b) :
    (evaluate x).map (relativeExtendedFatLabelMap F p) ≫ relativeFatEvaluationComparison F x b =
      relativeFatEvaluationComparison F x a ≫ (relativeTotalFreshMixedMarkedNerve F x).map p := by
  have hp : Over.homMk p.left (Over.w p) = p := Over.homMk_eta p _
  let h : (evaluate x).map (relativeExtendedFatLabelMap F (Over.homMk p.left (Over.w p))) ≫
        relativeFatEvaluationComparison F x b =
      relativeFatEvaluationComparison F x a ≫
        (relativeTotalFreshMixedMarkedNerve F x).map (Over.homMk p.left (Over.w p)) :=
    relativeFatEvaluationComparison_naturalityAux F x a b p.left (Over.w p)
  exact hp ▸ h

private theorem cancellation_paste {C : Type*} [Category* C]
    {A B C' P A' B' C'' P' : C}
    {f : A ⟶ B} {g : A ⟶ C'} {l : B ⟶ P} {r : C' ⟶ P}
    {f' : A' ⟶ B'} {g' : A' ⟶ C''} {l' : B' ⟶ P'} {r' : C'' ⟶ P'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C' ⟶ C''} {p : P ⟶ P'}
    [Mono p] (sq : CommSq f' g' l' r')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')
    (hl : l ≫ p = b ≫ l') (hr : r ≫ p = c ≫ r') :
    f ≫ l = g ≫ r := by
  apply (cancel_mono p).1
  calc
    (f ≫ l) ≫ p = a ≫ (f' ≫ l') := by
      rw [Category.assoc, hl, ← Category.assoc f, hf, Category.assoc]
    _ = a ≫ (g' ≫ r') := congrArg (a ≫ ·) sq.w
    _ = (g ≫ r) ≫ p := by
      rw [Category.assoc g, hr, ← Category.assoc g, hg, Category.assoc]

variable {A B C P : SmallSimplicialCategory.{u}} {a : A ⟶ D} {b : B ⟶ D} {c : C ⟶ D} {p : P ⟶ D}
  {f : Over.mk a ⟶ Over.mk b} {g : Over.mk a ⟶ Over.mk c}
  {l : Over.mk b ⟶ Over.mk p} {r : Over.mk c ⟶ Over.mk p}

/-- The square with the actual four extended fat bars and actual
adjoint relabelings commutes. -/
theorem relativeExtendedFatSquare (sq : CommSq f g l r) :
    CommSq (relativeExtendedFatLabelMap F f) (relativeExtendedFatLabelMap F g)
      (relativeExtendedFatLabelMap F l) (relativeExtendedFatLabelMap F r) := by
  constructor
  apply marked_component_ext
  intro x
  let E := evaluate x
  let T := relativeTotalFreshMixedMarkedNerve F x
  let hf := relativeFatEvaluationComparison_naturality F x f
  let hg := relativeFatEvaluationComparison_naturality F x g
  let hl := relativeFatEvaluationComparison_naturality F x l
  let hr := relativeFatEvaluationComparison_naturality F x r
  change E.map (relativeExtendedFatLabelMap F f ≫ relativeExtendedFatLabelMap F l) =
    E.map (relativeExtendedFatLabelMap F g ≫ relativeExtendedFatLabelMap F r)
  exact (E.map_comp _ _).trans ((cancellation_paste (T.map_commSq sq) hf hg hl hr).trans
    (E.map_comp _ _).symm)

/-- For a pushout along a Bergner cofibration, the square of the
original extended fat bars is a projective homotopy pushout. -/
theorem isHomotopyPushout_relativeExtendedFatSquare [ModelCategory MarkedSSet.{u}]
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (sq : IsPushout f g l r) (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    IsHomotopyPushout (relativeExtendedFatSquare F sq.toCommSq) := by
  apply (isHomotopyPushout_iff_evaluate hC hW hPC hPW _).2
  intro x
  let S := (evaluate x).map_commSq (relativeExtendedFatSquare F sq.toCommSq)
  let T := (relativeTotalFreshMixedMarkedNerve F x).map_commSq sq.toCommSq
  let hf := relativeFatEvaluationComparison_naturality F x f
  let hg' := relativeFatEvaluationComparison_naturality F x g
  let hl := relativeFatEvaluationComparison_naturality F x l
  let hr := relativeFatEvaluationComparison_naturality F x r
  exact (isHomotopyPushout_iff_of_objectwise_comparison S T hf hg' hl hr).2
    (isHomotopyPushout_relativeTotalFreshMixedMarkedNerve F x hC hW sq hg)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
