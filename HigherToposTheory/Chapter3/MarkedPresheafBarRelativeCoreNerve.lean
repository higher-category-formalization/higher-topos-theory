module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCore
public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafCoreDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCore
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientTransport

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

private theorem coreValueAct_val {d : SimplexCategoryᵒᵖ} {y z : D} (g : (y ⟶[SSet.{u}] z).obj d)
    (v : (markedCore (F.value z)).obj d) :
    (barValueAct (markedCoreDiagram F) g v).val = barValueAct F g v.val := by
  let ff := markedCoreDiagramInclusion F
  have hh := (barAct_transport ff g v).symm
  dsimp only [ff, markedCoreDiagramInclusion] at hh
  rw [component_ofMarkedComponents, component_ofMarkedComponents] at hh
  have hl := coreInclusion_hom (F.value y)
  have hr := coreInclusion_hom (F.value z)
  change (coreInclusion (F.value y)).hom.app d (barValueAct (markedCoreDiagram F) g v) =
    barValueAct F g ((coreInclusion (F.value z)).hom.app d v) at hh
  rw [hl, hr] at hh
  exact hh

private def relativeCoreComponent {d : SimplexCategoryᵒᵖ}
    (v : ((markedCoreDiagram F).diagram.presheaf.value x).obj d) :
    MarkedBarRelativeFactorization i (markedCoreDiagram F) x d v ⥤
      MarkedBarRelativeFactorization i F x d v.val where
  obj a := ⟨a.label, a.connector, a.coefficient.val,
    (coreValueAct_val F a.connector a.coefficient).symm.trans (congrArg Subtype.val a.augmentation)⟩
  map {a b} f := by
    change MarkedBarRelativeFactorization.Hom a b at f
    exact ⟨f.val, f.property.1, (coreValueAct_val F _ _).symm.trans (congrArg Subtype.val f.property.2)⟩
  map_id a := rfl
  map_comp f g := rfl

/-- Include the original coefficient cores at each relative
factorization, retaining the full connector and all smaller labels. -/
def markedBarRelativeCoreInclude (d : SimplexCategoryᵒᵖ) :
    MarkedBarRelativeCategory i (markedCoreDiagram F) x d ⥤ MarkedBarRelativeCategory i F x d :=
  Sigma.desc fun v ↦ relativeCoreComponent i F x v ⋙ Sigma.incl v.val

private theorem markedBarRelativeCoreInclude_labels (d : SimplexCategoryᵒᵖ) :
    markedBarRelativeCoreInclude i F x d ⋙ markedBarRelativeLabels i F x d =
      markedBarRelativeLabels i (markedCoreDiagram F) x d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f
  rfl

/-- The inclusion of the actual coefficient cores commutes with every
vertical simplex operator. -/
theorem markedBarRelativeCoreInclude_vertical {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    markedBarRelativeCoreInclude i F x d ⋙ markedBarRelativeDegreeMap i F x k =
      markedBarRelativeDegreeMap i (markedCoreDiagram F) x k ⋙ markedBarRelativeCoreInclude i F x e := by
  apply relativeDegreeMap_ext
  · rintro ⟨v, a⟩
    rfl
  · rw [Functor.assoc, Functor.assoc, markedBarRelativeDegreeMap_labels,
      markedBarRelativeCoreInclude_labels, ← Functor.assoc, markedBarRelativeCoreInclude_labels,
      markedBarRelativeDegreeMap_labels]

/-- The inclusion of the actual coefficient cores commutes with the
original enriched relabeling. -/
theorem markedBarRelativeCoreInclude_relabel {A : SmallSimplicialCategory.{u}} (j : A ⟶ B) (d : SimplexCategoryᵒᵖ) :
    markedBarRelativeCoreInclude (j ≫ i) F x d ⋙ markedBarRelativeRelabel i F x j d =
      markedBarRelativeRelabel i (markedCoreDiagram F) x j d ⋙ markedBarRelativeCoreInclude i F x d := by
  apply relativeDegreeMap_ext
  · rintro ⟨v, a⟩
    rfl
  · rw [Functor.assoc, Functor.assoc, markedBarRelativeRelabel_labels,
      markedBarRelativeCoreInclude_labels, ← Functor.assoc, markedBarRelativeCoreInclude_labels,
      markedBarRelativeRelabel_labels]

/-- A native relative chain with core coefficients maps to the exact
chain with those same coefficients regarded in the original diagram. -/
theorem markedBarRelativeCoreInclude_chain (d : SimplexCategoryᵒᵖ) (n : ℕ)
    (a : MarkedBarRelativeChain i (markedCoreDiagram F) x d n) :
    a.toRelativeCategory ⋙ markedBarRelativeCoreInclude i F x d =
      ((markedBarRelativeCoreChainEquiv i F x n d a).val).toRelativeCategory := by
  apply markedBarRelativeChainEquiv.injective
  rw [show markedBarRelativeChainEquiv _ = markedBarRelativeOfEvaluation _ from rfl,
    show markedBarRelativeChainEquiv _ = markedBarRelativeOfEvaluation _ from rfl,
    MarkedBarRelativeChain.ofEvaluation_toRelativeCategory]
  let b := markedBarRelativeCoreChainEquiv i F x n d a
  have h : (markedBarRelativeOfEvaluation (a.toRelativeCategory ⋙ markedBarRelativeCoreInclude i F x d)).1 = b.val.1 := by
    change (a.toRelativeCategory ⋙ markedBarRelativeCoreInclude i F x d) ⋙ markedBarRelativeLabels i F x d = a.1
    rw [Functor.assoc, markedBarRelativeCoreInclude_labels, MarkedBarRelativeChain.toRelativeCategory_labels]
  refine Sigma.ext h (heq_of_eq (Prod.ext ?_ ?_))
  · have hh := (Sigma.ext_iff.1 a.ofEvaluation_toRelativeCategory).2
    have h₁ : (markedBarRelativeOfEvaluation a.toRelativeCategory).2 = a.2 := eq_of_heq hh
    have h₂ := congrArg Prod.fst h₁
    exact h₂
  · have hh := (Sigma.ext_iff.1 a.ofEvaluation_toRelativeCategory).2
    have h₁ : (markedBarRelativeOfEvaluation a.toRelativeCategory).2 = a.2 := eq_of_heq hh
    have h₂ := congrArg (fun v ↦ v.2.val) h₁
    exact h₂

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
