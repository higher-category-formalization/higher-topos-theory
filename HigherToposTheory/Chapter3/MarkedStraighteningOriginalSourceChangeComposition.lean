module

public import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {U T S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private theorem forget_sourceChange_transport (p : U ⟶ T)
    (φ : coherentRealization.obj T ⟶ B) (X : MarkedSSetOver U) :
    ∃ e, (forget (B := B)).map ((coherentMarkedStraighteningSourceChange p φ).hom.app X) = eqToHom e := by
  let P : Over U := Over.mk X.hom.hom
  let e := congrArg diagramFromLeg (composeLeg p φ P)
  exact ⟨e, rfl⟩

private theorem markedBasePushforward_comp (p : U ⟶ T) (q : T ⟶ S) :
    Over.map (sharp.map (p ≫ q)) = Over.map (sharp.map p) ⋙ Over.map (sharp.map q) := by
  rw [sharp.map_comp, Over.mapComp_eq]

private theorem coherentRealization_baseLabel_comp (p : U ⟶ T) (q : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) :
    coherentRealization.map (p ≫ q) ≫ φ = coherentRealization.map p ≫ (coherentRealization.map q ≫ φ) := by
  rw [coherentRealization.map_comp, Category.assoc]

/-- The original marked source changes compose with the actual marked
slice pushforwards and the actual realized label maps. -/
private theorem coherentMarkedStraighteningSourceChange_comp (p : U ⟶ T) (q : T ⟶ S)
    (φ : coherentRealization.obj S ⟶ B) (X : MarkedSSetOver U) :
    (coherentMarkedStraighteningSourceChange (p ≫ q) φ).hom.app X ≫
      eqToHom (congrArg (fun ψ ↦ (coherentMarkedStraighteningFunctor ψ).obj X)
        (coherentRealization_baseLabel_comp p q φ)) =
    (coherentMarkedStraighteningFunctor φ).map
      (eqToHom (congrArg (fun L ↦ L.obj X) (markedBasePushforward_comp p q))) ≫
      (coherentMarkedStraighteningSourceChange q φ).hom.app ((Over.map (sharp.map p)).obj X) ≫
      (coherentMarkedStraighteningSourceChange p (coherentRealization.map q ≫ φ)).hom.app X := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  let V := forget (B := B)
  let F := coherentMarkedStraighteningFunctor φ
  let P := Over.map (sharp.map p)
  let a := (coherentMarkedStraighteningSourceChange (p ≫ q) φ).hom.app X
  let b := (coherentMarkedStraighteningSourceChange q φ).hom.app (P.obj X)
  let c := (coherentMarkedStraighteningSourceChange p (coherentRealization.map q ≫ φ)).hom.app X
  let t := congrArg (fun ψ ↦ (coherentMarkedStraighteningFunctor ψ).obj X)
    (coherentRealization_baseLabel_comp p q φ)
  let s := congrArg (fun (L : MarkedSSetOver U ⥤ MarkedSSetOver S) ↦ L.obj X)
    (markedBasePushforward_comp p q)
  change V.map (a ≫ eqToHom t) = V.map (F.map (eqToHom s) ≫ b ≫ c)
  obtain ⟨_, ha⟩ := forget_sourceChange_transport (p ≫ q) φ X
  obtain ⟨_, hb⟩ := forget_sourceChange_transport q φ (P.obj X)
  obtain ⟨_, hc⟩ := forget_sourceChange_transport p (coherentRealization.map q ≫ φ) X
  change V.map a = _ at ha
  change V.map b = _ at hb
  change V.map c = _ at hc
  have ht := eqToHom_map V t
  have hs : V.map (F.map (eqToHom s)) = eqToHom (congrArg (F ⋙ V).obj s) :=
    eqToHom_map (F ⋙ V) s
  simp only [Functor.map_comp, ht, hs, ha, hb, hc, eqToHom_trans]

end
end HigherToposTheory
