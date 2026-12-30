module

import HigherToposTheory.Chapter7.StrictSheafMayerVietoris

/-!
Import regression test: the Mayer–Vietoris squares of strict simplicial sheaves can be used after
importing only `HigherToposTheory.Chapter7.StrictSheafMayerVietoris`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace

universe u

example {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    {hG : ∀ V, (G.obj V).KanComplex} (hs : IsSheaf (strictPresheafDiagramOfSpace G hG))
    (U V : Opens X) :
    IsHomotopyCartesian
      (G.map (homOfLE le_sup_left : U ⟶ U ⊔ V).op) (G.map (homOfLE le_sup_right : V ⟶ U ⊔ V).op)
      (G.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op)
      (G.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op) :=
  hs.isHomotopyCartesian_strict U V

example {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S} (w : fst ≫ f = snd ≫ g) :
    IsPullbackSquare (strictKanSquareNerve fst snd f g w) ↔ IsHomotopyCartesian fst snd f g :=
  isPullbackSquare_strictKanSquareNerve_iff_isHomotopyCartesian w
