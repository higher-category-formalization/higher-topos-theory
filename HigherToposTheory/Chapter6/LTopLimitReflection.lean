module

public import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.ConservativeLimitLegs
import HigherToposTheory.Chapter6.JointlyConservativeFamilies
import HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter6.LTopSubcategory
import all HigherToposTheory.Chapter6.SmallLimitReduction

/-!
# Limits of ∞-topoi are detected in `Cat∞`

A cone in the ∞-category `LTop` of ∞-topoi and inverse image functors is a limit cone if the
underlying cone of ∞-categories is one (`isLimitDiagram_LTop_of_isLimitDiagram_catInfinity`). No
assumption on the diagram is needed besides that its limit in `Cat∞`, together with the legs, lies
in `LTop`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open LeftExactInfinityCategories

noncomputable section

private theorem edgeFunctor_eq {x y : catInfinity.{u} _⦋0⦌} (e : Edge x y)
    (a : catInfinity.{u} _⦋1⦌) (h : e.edge = a) :
    edgeFunctor e = eqToHom (by rw [← h, e.src_eq]) ≫ edgeFunctor (Edge.mk' a) ≫
      eqToHom (by rw [← h, e.tgt_eq]) := by
  obtain ⟨s, rfl, rfl⟩ := e
  subst h
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem limitConeLeg_edge_eq_leftConeEdge {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (k : K _⦋0⦌) :
    (limitConeLeg q k).edge = SSet.yonedaEquiv (leftConeEdge q k) := by
  have hk : SSet.const k = SSet.yonedaEquiv.symm k :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  rw [limitConeLeg_edge, hk]
  rfl

private theorem IsLTopMorphism.comp_eqToHom {X Y Y' : SSet.{u + 1}} {f : X ⟶ Y}
    (hf : IsLTopMorphism.{u} f) (h : Y = Y') : IsLTopMorphism.{u} (f ≫ eqToHom h) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id]

/-- **Limits of ∞-topoi are detected in `Cat∞`.** Let `q` be a cone of ∞-topoi and inverse image
functors. If its underlying cone of ∞-categories is a limit cone, then `q` is a limit cone in the
∞-category `LTop` of ∞-topoi and inverse image functors: a functor from an ∞-topos to the limit
preserves small colimits and finite limits as soon as its composites with the legs do, since the
legs are jointly conservative. -/
theorem isLimitDiagram_LTop_of_isLimitDiagram_catInfinity {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ LTop.{u}) (hLim : IsLimitDiagram (q ≫ LTop.{u}.ι)) :
    IsLimitDiagram q := by
  apply isLimitDiagram_LTop_of_detection q hLim
  intro Z hZ f h
  have hq (k : K _⦋0⦌) := (mem_LTop_edge_iff _).1 (show SSet.yonedaEquiv
      (leftConeEdge (q ≫ LTop.{u}.ι) k) ∈ LTop.{u}.obj (op ⦋1⦌) from
    (SSet.yonedaEquiv (leftConeEdge q k)).property)
  let G (k : K _⦋0⦌) := edgeFunctor (limitConeLeg (q ≫ LTop.{u}.ι) k)
  have hE (k : K _⦋0⦌) := edgeFunctor_eq (limitConeLeg (q ≫ LTop.{u}.ι) k) _
    (limitConeLeg_edge_eq_leftConeEdge _ k)
  have hqc (x : catInfinity.{u + 1} _⦋0⦌) : (catInfinity.vertexEquiv x).1.Quasicategory :=
    (catInfinity.vertexEquiv x).2
  have hG : JointlyConservative G := fun s hs ↦ isEquivalenceEdge_of_isLimitDiagram hLim s hs
  refine hG.isLTopMorphism ?_ (fun k ↦ ?_) f fun k ↦ ?_
  · exact (mem_LTop_vertex_iff _).1
      (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)).property
  · change IsLTopMorphism (edgeFunctor _)
    rw [hE k]
    exact isLTopMorphism_of_eqToHom_both _ _ (hq k).2.2
  · refine (congrArg (fun g ↦ IsLTopMorphism.{u} (f ≫ g)) (hE k)).mpr ?_
    have h' := (h k).comp_eqToHom (Y' := (catInfinity.vertexEquiv
      ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ q ≫ LTop.{u}.ι).app (op ⦋0⦌) k)).1)
      (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1)
        ((congrArg (catInfinity.{u + 1}.δ (0 : Fin 2))
          (limitConeLeg_edge_eq_leftConeEdge (q ≫ LTop.{u}.ι) k)).symm.trans
            (limitConeLeg (q ≫ LTop.{u}.ι) k).tgt_eq))
    rw [Category.assoc, Category.assoc] at h'
    exact h'

end

end HigherToposTheory
