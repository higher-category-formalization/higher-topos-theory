module

public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [ModelCategory A] [ModelCategory B] [ModelCategory C] [ModelCategory D]
  {RA : A ⥤ B} {RB : B ⥤ D} {LC : B ⥤ A} {LD : D ⥤ B}
  {RC : A ⥤ C} {RD : C ⥤ D} {LE : C ⥤ A} {LF : D ⥤ C}
  {u : LC ⊣ RA} {v : LD ⊣ RB} {w : LE ⊣ RC} {t : LF ⊣ RD}

/-- Point-set base-change isomorphisms commute with the derived images
of localized isomorphisms between fibrant objects. The comparison
keeps the original natural isomorphism as its two endpoint maps. -/
private theorem fibrantLocalizedMap_paste_iso
    (hu : IsQuillenAdjunction u) (hv : IsQuillenAdjunction v)
    (hw : IsQuillenAdjunction w) (ht : IsQuillenAdjunction t)
    (ρ : RA ⋙ RB ≅ RC ⋙ RD)
    {F G : A} [IsFibrant F] [IsFibrant G]
    (e : Q[A].obj F ≅ Q[A].obj G) :
    letI : IsFibrant (RA.obj F) := hu.isFibrant_rightObj F
    letI : IsFibrant (RA.obj G) := hu.isFibrant_rightObj G
    letI : IsFibrant (RC.obj F) := hw.isFibrant_rightObj F
    letI : IsFibrant (RC.obj G) := hw.isFibrant_rightObj G
    fibrantLocalizedMap hv (fibrantLocalizedMap hu e.hom) ≫ Q[D].map (ρ.hom.app G) =
      Q[D].map (ρ.hom.app F) ≫ fibrantLocalizedMap ht (fibrantLocalizedMap hw e.hom) := by
  obtain ⟨H, p, q, hH, hp, hq, h⟩ := exists_fibrantTrivialFibrationSpan e
  let : IsFibrant H := hH
  let : IsFibrant (RA.obj F) := hu.isFibrant_rightObj F
  let : IsFibrant (RA.obj G) := hu.isFibrant_rightObj G
  let : IsFibrant (RC.obj F) := hw.isFibrant_rightObj F
  let : IsFibrant (RC.obj G) := hw.isFibrant_rightObj G
  let : IsFibrant (RA.obj H) := hu.isFibrant_rightObj H
  let : IsFibrant (RC.obj H) := hw.isFibrant_rightObj H
  have hp' : trivialFibrations B (RA.map p) := hu.map_trivialFibration p hp
  have hpp : trivialFibrations D (RB.map (RA.map p)) := hv.map_trivialFibration _ hp'
  let : IsIso (Q[D].map (RB.map (RA.map p))) :=
    Localization.inverts Q[D] (weakEquivalences D) _ hpp.2
  have h₁ : Q[D].map (RB.map (RA.map p)) ≫ fibrantLocalizedMap hv (fibrantLocalizedMap hu e.hom) =
      Q[D].map (RB.map (RA.map q)) :=
    fibrantLocalizedMap_span hv _ _ _ (fibrantLocalizedMap_span hu p q e.hom h)
  have h₂ : Q[D].map (RD.map (RC.map p)) ≫ fibrantLocalizedMap ht (fibrantLocalizedMap hw e.hom) =
      Q[D].map (RD.map (RC.map q)) :=
    fibrantLocalizedMap_span ht _ _ _ (fibrantLocalizedMap_span hw p q e.hom h)
  have hρ {V W : A} (f : V ⟶ W) :
      Q[D].map (RB.map (RA.map f)) ≫ Q[D].map (ρ.hom.app W) =
        Q[D].map (ρ.hom.app V) ≫ Q[D].map (RD.map (RC.map f)) := by
    rw [← Q[D].map_comp, ← Q[D].map_comp]
    exact congrArg Q[D].map (ρ.hom.naturality f)
  apply (cancel_epi (Q[D].map (RB.map (RA.map p)))).1
  rw [← Category.assoc, h₁, hρ q, ← Category.assoc, hρ p, Category.assoc, h₂]

end
end HigherToposTheory
