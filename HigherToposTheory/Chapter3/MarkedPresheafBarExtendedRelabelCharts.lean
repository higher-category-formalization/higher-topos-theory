module

public import HigherToposTheory.Chapter3.MarkedPresheafBarComposedDegreeRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarComposedDegreeRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafFreeExtensionComposition
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedHorizontalCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedDegree
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet MonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

private abbrev τ := (markedRestrictionCompositionIso i j).hom.app F
private abbrev GA := (restrict (j ≫ i)).obj F
private abbrev GB := (restrict i).obj F
private theorem paste_free_relabel_chart {C : Type*} [Category* C] {P Q R S T U V W X : C}
    {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {d : P ⟶ T} {e : T ⟶ R}
    {u : T ⟶ U} {v : U ⟶ V} {w : V ⟶ S} {x : U ⟶ W} {y : W ⟶ X} {z : X ⟶ V} {t : P ⟶ W}
    (h₁ : a ≫ b = d ≫ e) (h₂ : e ≫ c = u ≫ v ≫ w) (h₃ : v = x ≫ y ≫ z)
    (h₄ : d ≫ u ≫ x = t) :
    a ≫ b ≫ c = t ≫ y ≫ z ≫ w := by
  rw [← Category.assoc a, h₁, Category.assoc d, h₂, h₃]
  calc
    _ = (d ≫ u ≫ x) ≫ y ≫ z ≫ w := by simp only [Category.assoc]
    _ = _ := congrArg (· ≫ y ≫ z ≫ w) h₄

private theorem markedExtendedFreeChart_relabel (n : ℕ) (b : Fin (n + 1) → A) :
    (extend (j ≫ i)).map (markedBarHorizontalFreeChart (GA i j F) n b) ≫
      markedBarComposedDegreeRelabel i j F (op ⦋n⦌) =
    (extendFreeMarkedEvaluationIso (j ≫ i) (b 0)).hom.app (markedBarChain (GA i j F) n b) ≫
      (freeMarkedEvaluation (i.obj (j.obj (b 0)))).map (markedBarChainRelabel j (τ i j F) n b) ≫
      (extendFreeMarkedEvaluationIso i (j.obj (b 0))).inv.app (markedBarChain (GB i F) n (j.obj ∘ b)) ≫
      (extend i).map (markedBarHorizontalFreeChart (GB i F) n (j.obj ∘ b)) := by
  let L := extend i
  let K := extend (j ≫ i)
  let J := extend j
  let γ := markedExtensionCompositionIso i j
  let M := markedBarChain (GA i j F) n b
  let N := markedBarChain (GB i F) n (j.obj ∘ b)
  let s := markedBarChainRelabel j (τ i j F) n b
  let u := markedBarHorizontalFreeChart (GA i j F) n b
  let v := markedBarHorizontalFreeChart (GB i F) n (j.obj ∘ b)
  let w := markedBarFreeExtensionRelabel j (τ i j F) (op ⦋n⦌)
  let ξ₀ := extendFreeMarkedEvaluationIso (j ≫ i) (b 0)
  let ξ₁ := extendFreeMarkedEvaluationIso j (b 0)
  let ξ₂ := extendFreeMarkedEvaluationIso i (j.obj (b 0))
  let f := freeMarkedEvaluation (j.obj (b 0))
  let h := freeMarkedEvaluation (i.obj (j.obj (b 0)))
  have hs : L.map (f.map s) = ξ₂.hom.app M ≫ h.map s ≫ ξ₂.inv.app N := by
    apply (cancel_mono (ξ₂.hom.app N)).1
    simp only [Category.assoc, Iso.inv_hom_id_app]
    exact ξ₂.hom.naturality s
  have h₁ : K.map u ≫ γ.hom.app ((markedBarSimplicialDiagram (GA i j F)).obj (op ⦋n⦌)) =
      γ.hom.app ((freeMarkedEvaluation (b 0)).obj M) ≫ L.map (J.map u) :=
    γ.hom.naturality u
  have h₂ : L.map (J.map u) ≫ L.map w =
      L.map (ξ₁.hom.app M) ≫ L.map (f.map s) ≫ L.map v := by
    have he := congrArg L.map (markedBarFreeExtensionRelabel_chart j (τ i j F) n b)
    rw [L.map_comp, L.map_comp, L.map_comp] at he
    exact he
  have h₄ : γ.hom.app ((freeMarkedEvaluation (b 0)).obj M) ≫ L.map (ξ₁.hom.app M) ≫ ξ₂.hom.app M =
      ξ₀.hom.app M := extendFreeMarkedEvaluationIso_hom_composition i j (b 0) M
  change K.map u ≫ γ.hom.app _ ≫ L.map w =
    ξ₀.hom.app M ≫ h.map s ≫ ξ₂.inv.app N ≫ L.map v
  exact paste_free_relabel_chart h₁ h₂ hs h₄

variable (x : D)

/-- Relabeling an original extended coefficient leaves its connector
in the full label intact and relabels only the original smaller
chain and its coefficient. -/
def markedExtendedBarCoefficientRelabel (n : ℕ) (b : Fin (n + 1) → A) :
    markedExtendedBarCoefficient (j ≫ i) F x n b ⟶
      markedExtendedBarCoefficient i F x n (j.obj ∘ b) := by
  exact sharp.obj (x ⟶[SSet.{u}] i.obj (j.obj (b 0))) ◁ markedBarChainRelabel j (τ i j F) n b

/-- Evaluation of the original extended relabel acts on every
original coefficient chart by its exact smaller-label relabel. -/
theorem markedExtendedBarDegreeCoefficientInclusion_relabel (n : ℕ) (b : Fin (n + 1) → A) :
    markedExtendedBarDegreeCoefficientInclusion (j ≫ i) F x n b ≫
      (evaluate x).map (markedBarComposedDegreeRelabel i j F (op ⦋n⦌)) =
    markedExtendedBarCoefficientRelabel i j F x n b ≫
      markedExtendedBarDegreeCoefficientInclusion i F x n (j.obj ∘ b) := by
  let E := evaluate x
  let K := extend (j ≫ i)
  let L := extend i
  let M := markedBarChain (GA i j F) n b
  let N := markedBarChain (GB i F) n (j.obj ∘ b)
  let y := i.obj (j.obj (b 0))
  let m := markedBarChainRelabel j (τ i j F) n b
  let f := freeMarkedEvaluation y
  let a := freeMarkedEvaluationValueIso y x M
  let b' := freeMarkedEvaluationValueIso y x N
  let ξ₀ := extendFreeMarkedEvaluationIso (j ≫ i) (b 0)
  let ξ₂ := extendFreeMarkedEvaluationIso i (j.obj (b 0))
  let z := markedExtendedBarCoefficientRelabel i j F x n b
  let u := markedBarHorizontalFreeChart (GA i j F) n b
  let v := markedBarHorizontalFreeChart (GB i F) n (j.obj ∘ b)
  let r := markedBarComposedDegreeRelabel i j F (op ⦋n⦌)
  have h : a.inv ≫ E.map (f.map m) = z ≫ b'.inv := by
    apply (cancel_mono b'.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have w := freeMarkedEvaluation_map_component y x m
    change E.map (f.map m) ≫ b'.hom = a.hom ≫ z at w
    rw [w, Iso.inv_hom_id_assoc]
  have h₀ : ξ₀.inv.app M ≫ K.map u ≫ r = f.map m ≫ ξ₂.inv.app N ≫ L.map v :=
    (congrArg (ξ₀.inv.app M ≫ ·) (markedExtendedFreeChart_relabel i j F n b)).trans
      (Iso.inv_hom_id_app_assoc ξ₀ M _)
  rw [extendedFreeIncl, extendedFreeIncl]
  change (a.inv ≫ E.map (ξ₀.inv.app M)) ≫ E.map (K.map u) ≫ E.map r =
    z ≫ (b'.inv ≫ E.map (ξ₂.inv.app N)) ≫ E.map (L.map v)
  simp only [Category.assoc]
  rw [← E.map_comp, ← E.map_comp, h₀, E.map_comp, ← Category.assoc a.inv, h, Category.assoc, E.map_comp]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
