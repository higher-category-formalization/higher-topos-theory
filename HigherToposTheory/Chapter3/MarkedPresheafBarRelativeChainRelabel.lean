module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarChainRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) (d : SimplexCategoryᵒᵖ)

/-- The original relative relabeling acts only on the smaller label
word, retaining the initial full connector and terminal coefficient. -/
def MarkedBarRelativeChain.relabel {n : ℕ} (a : MarkedBarRelativeChain (j ≫ i) F x d n) :
    MarkedBarRelativeChain i F x d n :=
  ⟨a.1 ⋙ degreeFunctor j d, a.2.1, a.2.2⟩

/-- Assemble the original relative relabeling on the exact native
chain of factorizations. -/
theorem markedBarRelativeChain_toRelativeCategory_relabel {n : ℕ}
    (a : MarkedBarRelativeChain (j ≫ i) F x d n) :
    (a.relabel i j F x d).toRelativeCategory =
      a.toRelativeCategory ⋙ markedBarRelativeRelabel i F x j d := by
  apply markedBarRelativeChainEquiv.injective
  change markedBarRelativeOfEvaluation (a.relabel i j F x d).toRelativeCategory =
    markedBarRelativeOfEvaluation (a.toRelativeCategory ⋙ markedBarRelativeRelabel i F x j d)
  rw [MarkedBarRelativeChain.ofEvaluation_toRelativeCategory]
  have h (c : ComposableArrows (MarkedBarRelativeCategory (j ≫ i) F x d) n) :
      markedBarRelativeOfEvaluation (c ⋙ markedBarRelativeRelabel i F x j d) =
        (markedBarRelativeOfEvaluation c).relabel i j F x d := by
    refine Sigma.ext ?_ ?_
    · change (c ⋙ markedBarRelativeRelabel i F x j d) ⋙ markedBarRelativeLabels i F x d =
        (c ⋙ markedBarRelativeLabels (j ≫ i) F x d) ⋙ degreeFunctor j d
      rw [Functor.assoc, markedBarRelativeRelabel_labels, ← Functor.assoc]
    · rfl
  rw [h, MarkedBarRelativeChain.ofEvaluation_toRelativeCategory]

private theorem relabeledCoeff_same_value (b : A) :
    markedBarChainRelabelValue j ((markedRestrictionCompositionIso i j).hom.app F) b =
      𝟙 (F.value (i.obj (j.obj b))) := by
  change component ((markedRestrictionCompositionIso i j).hom.app F) b ≫ 𝟙 _ = _
  rw [markedRestrictionCompositionIso_component, Category.comp_id]

/-- The native relabel of a relative coefficient word agrees with its
exact chart after relabeling only the smaller arrows. -/
private theorem markedBarRelativeChainOfCoefficient_relabel (n : ℕ) (b : Fin (n + 1) → A)
    (g : (x ⟶[SSet.{u}] i.obj (j.obj (b 0))).obj d)
    (w : (markedBarChain ((restrict (j ≫ i)).obj F) n b).obj.obj d) :
    (markedBarRelativeChainOfCoefficient (j ≫ i) F x d n b (g, w)).relabel i j F x d =
      markedBarRelativeChainOfCoefficient i F x d n (j.obj ∘ b)
        (g, (markedBarChainRelabel j ((markedRestrictionCompositionIso i j).hom.app F) n b).hom.app d w) := by
  let f := (markedRestrictionCompositionIso i j).hom.app F
  let G := (restrict (j ≫ i)).obj F
  let H := (restrict i).obj F
  let p := markedBarChainCoefficientEquiv G d n b w
  let q := markedBarChainCoefficientEquiv H d n (j.obj ∘ b) ((markedBarChainRelabel j f n b).hom.app d w)
  let a := labelChainOfSuccessors d n b p.1
  let c := labelChainOfSuccessors d n (j.obj ∘ b) q.1
  have he := markedBarChainCoefficientEquiv_relabel j f d n b w
  have hr (k : Fin n) : q.1 k = (j.map (b k.castSucc) (b k.succ)).app d (p.1 k) :=
    congrFun (congrArg Prod.fst he) k
  have ht : q.2 = (markedBarChainRelabelValue j f (b (Fin.last n))).hom.app d p.2 :=
    congrArg Prod.snd he
  have hl : a ⋙ degreeFunctor j d = c := by
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun k hk ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let l : Fin n := ⟨k, hk⟩
    change (degreeFunctor j d).map (a.map (homOfLE l.castSucc_le_succ)) =
      c.map (homOfLE l.castSucc_le_succ)
    rw [show a.map (homOfLE l.castSucc_le_succ) = p.1 l from labelChainOfSuccessors_map d n b p.1 l,
      show c.map (homOfLE l.castSucc_le_succ) = q.1 l from labelChainOfSuccessors_map d n (j.obj ∘ b) q.1 l]
    exact (hr l).symm
  refine Sigma.ext hl (heq_of_eq (Prod.ext rfl ?_))
  have z := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom (relabeledCoeff_same_value i j F (b (Fin.last n)))) d) p.2
  exact (ht.trans z).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
