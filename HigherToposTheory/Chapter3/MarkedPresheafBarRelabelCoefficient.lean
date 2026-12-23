module

public import HigherToposTheory.Chapter3.MarkedPresheafBarNativeChainRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarChainRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarFunctorial
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarFunctorial
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)
  {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H) (x : A) (d : SimplexCategoryᵒᵖ)

/-- On an original free summand, the native relabeling is determined by
the relabeled first arrow, successive label arrows and final coefficient. -/
private theorem markedBarNativeChainOfCoefficient_relabel (n : ℕ) (b : Fin (n + 1) → A)
    (s : (x ⟶[SSet.{u}] b 0).obj d) (z : (markedBarChain G n b).obj.obj d) :
    (markedBarNativeChainOfCoefficient d n G x b (s, z)).relabel j f x d =
      markedBarNativeChainOfCoefficient d n H (j.obj x) (j.obj ∘ b)
        ((j.map x (b 0)).app d s, (markedBarChainRelabel j f n b).hom.app d z) := by
  let p := markedBarChainCoefficientEquiv G d n b z
  let q := markedBarChainCoefficientEquiv H d n (j.obj ∘ b) ((markedBarChainRelabel j f n b).hom.app d z)
  let a := labelChainOfSuccessors d n b p.1
  let c := labelChainOfSuccessors d n (j.obj ∘ b) q.1
  have h := markedBarChainCoefficientEquiv_relabel j f d n b z
  have hr (k : Fin n) : q.1 k = (j.map (b k.castSucc) (b k.succ)).app d (p.1 k) :=
    congrFun (congrArg Prod.fst h) k
  have ht : q.2 = (markedBarChainRelabelValue j f (b (Fin.last n))).hom.app d p.2 :=
    congrArg Prod.snd h
  have hlabel : a ⋙ degreeFunctor j d = c := by
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun k hk ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let l : Fin n := ⟨k, hk⟩
    change (degreeFunctor j d).map (a.map (homOfLE l.castSucc_le_succ)) =
      c.map (homOfLE l.castSucc_le_succ)
    rw [show a.map (homOfLE l.castSucc_le_succ) = p.1 l from labelChainOfSuccessors_map d n b p.1 l,
      show c.map (homOfLE l.castSucc_le_succ) = q.1 l from labelChainOfSuccessors_map d n (j.obj ∘ b) q.1 l]
    exact (hr l).symm
  refine Sigma.ext hlabel (heq_of_eq (Prod.ext rfl ?_))
  exact ht.symm

/-- The actual marked coefficient chart commutes with transporting its
coefficients and relabeling its original indexing category. -/
private theorem markedBarCoefficientInclusion_relabel (n : ℕ) (b : Fin (n + 1) → A) :
    markedBarCoefficientInclusion G x n b ≫ markedBarHorizontalTransportValue f x (op ⦋n⦌) ≫
      markedBarHorizontalRelabelValue j H x (op ⦋n⦌) =
    (MarkedSSet.sharp.map (j.map x (b 0)) ⊗ₘ markedBarChainRelabel j f n b) ≫
      markedBarCoefficientInclusion H (j.obj x) n (j.obj ∘ b) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext e
  apply ConcreteCategory.hom_ext
  rintro ⟨s, z⟩
  let a := markedBarNativeChainOfCoefficient e n G x b (s, z)
  change a.toEvaluation ⋙ markedBarTransportEvaluation f x e ⋙ markedBarRelabelEvaluation j H x e =
    (markedBarNativeChainOfCoefficient e n H (j.obj x) (j.obj ∘ b)
      ((j.map x (b 0)).app e s, (markedBarChainRelabel j f n b).hom.app e z)).toEvaluation
  rw [← markedBarNativeChain_toEvaluation_relabel]
  exact congrArg MarkedBarNativeChain.toEvaluation (markedBarNativeChainOfCoefficient_relabel j f x e n b s z)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
