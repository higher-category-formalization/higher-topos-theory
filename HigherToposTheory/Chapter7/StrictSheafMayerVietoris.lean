module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace

import HigherToposTheory.Chapter6.KanArrowPushout
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelEdge
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Mayer–Vietoris squares of strict simplicial sheaves

Let `G` be a presheaf of Kan complexes on a topological space `X` whose diagram in the
infinity-category `spaces` is a sheaf. We show that for two open subsets `U` and `V` the square of
the restriction maps between `G(U ∪ V)`, `G(U)`, `G(V)` and `G(U ∩ V)` is homotopy Cartesian for the
Kan–Quillen model structure
([HTT Remark A.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=834)).
So the sheaf condition in `spaces` implies the condition on simplicial sets which is used for
sheaves on Heyting spaces in
[HTT §7.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=762).

* `isPullbackSquare_strictKanSquareNerve_iff_isHomotopyCartesian`: a commutative square of Kan
  complexes is homotopy Cartesian exactly when it gives a pullback square in `spaces`.
* `isPullbackSquare_posetSquare_iff_isHomotopyCartesian`: the same for the squares of values of a
  presheaf of Kan complexes on a poset.
* `IsSheaf.isHomotopyCartesian_strict`: the Mayer–Vietoris squares of a strict simplicial sheaf.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Square

variable {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
  {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

/-- **Homotopy Cartesian squares are pullback squares in spaces.** A commutative square of Kan
complexes is homotopy Cartesian if and only if the square which it defines in the infinity-category
`spaces` is a pullback square. -/
theorem isPullbackSquare_strictKanSquareNerve_iff_isHomotopyCartesian
    (w : fst ≫ f = snd ≫ g) :
    IsPullbackSquare (strictKanSquareNerve fst snd f g w) ↔ IsHomotopyCartesian fst snd f g := by
  let a : Arrow.mk snd ⟶ Arrow.mk f := Arrow.homMk fst g w
  have : (Arrow.mk snd).left.KanComplex := ‹P.KanComplex›
  have : (Arrow.mk snd).right.KanComplex := ‹B.KanComplex›
  have : (Arrow.mk f).left.KanComplex := ‹A.KanComplex›
  have : (Arrow.mk f).right.KanComplex := ‹S.KanComplex›
  exact (isPullbackSquare_strictKanSquareNerve_iff_isKanHomotopyCartesian a).trans
    (isKanHomotopyCartesian_iff_isHomotopyCartesian a)

end Square

/-- The diagram on the square poset given by the four sides of a diagram is the diagram. -/
private theorem strictSquareDiagram_eq (H : SquarePoset.{u} ⥤ SSet.{u})
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (w : H.map f₁ ≫ H.map g₁ = H.map f₂ ≫ H.map g₂) :
    strictSquareDiagram (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂) w = H := by
  have aux {A B : SSet.{u}} {x y : A ⟶ B} (h : x = y) : x = eqToHom rfl ≫ y ≫ eqToHom rfl := by
    rw [h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  let D := strictSquareDiagram (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂) w
  have hD {p : SquarePoset.{u}} (h : p ⟶ p) : D.map h = 𝟙 _ := by
    rw [Subsingleton.elim h (𝟙 p), D.map_id]
  have hH {p : SquarePoset.{u}} (h : p ⟶ p) : H.map h = 𝟙 _ := by
    rw [Subsingleton.elim h (𝟙 p), H.map_id]
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨i, j⟩⟩
    fin_cases i <;> fin_cases j <;> rfl
  · have h₁ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) : D.map h = H.map h :=
      (strictSquareDiagram_map₁ _ _ _ _ w h).trans (congrArg H.map (Subsingleton.elim _ _))
    have h₂ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩) : D.map h = H.map h :=
      (strictSquareDiagram_map₂ _ _ _ _ w h).trans (congrArg H.map (Subsingleton.elim _ _))
    have h₃ (h : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) : D.map h = H.map h :=
      (strictSquareDiagram_map₃ _ _ _ _ w h).trans (congrArg H.map (Subsingleton.elim _ _))
    have h₄ (h : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) : D.map h = H.map h :=
      (strictSquareDiagram_map₄ _ _ _ _ w h).trans (congrArg H.map (Subsingleton.elim _ _))
    have h₅ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) : D.map h = H.map h := by
      rw [Subsingleton.elim h (f₁ ≫ g₁), D.map_comp, H.map_comp, h₁, h₃]
      rfl
    rintro ⟨⟨i, j⟩⟩ ⟨⟨k, l⟩⟩ h
    have hle : (i, j) ≤ (k, l) := ULift.up_le.1 (leOfHom h)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | exact absurd hle (by decide)
      | exact aux ((hD h).trans (hH h).symm)
      | exact aux (h₁ h)
      | exact aux (h₂ h)
      | exact aux (h₃ h)
      | exact aux (h₄ h)
      | exact aux (h₅ h)

section Poset

variable {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B] (φ : P ≃o B)

/-- Let `F` be a presheaf of Kan complexes on a poset, and let `t ≤ x, y ≤ z`. The square with the
corners `F(z)`, `F(x)`, `F(y)` and `F(t)` is homotopy Cartesian if and only if it is a pullback
square in `spaces`. -/
theorem isPullbackSquare_posetSquare_iff_isHomotopyCartesian (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {z x y t : P} (hx : x ≤ z) (hy : y ≤ z) (htx : t ≤ x)
    (hty : t ≤ y) :
    IsPullbackSquare (posetSquare hx hy htx hty ≫ strictPresheafDiagram φ F hF) ↔
      IsHomotopyCartesian (F.map (homOfLE (φ.monotone hx)).op) (F.map (homOfLE (φ.monotone hy)).op)
        (F.map (homOfLE (φ.monotone htx)).op) (F.map (homOfLE (φ.monotone hty)).op) := by
  let G := posetSquareFunctor (φ.monotone hx) (φ.monotone hy) (φ.monotone htx) (φ.monotone hty)
  have h : posetSquare hx hy htx hty ≫ strictPresheafDiagram φ F hF =
      horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
        strictKanDiagramNerve (G ⋙ F) fun _ ↦ hF _ := by
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ strictKanDiagramNerve _ _) squareChart_eq)).trans (Category.assoc _ _ _)).symm
    refine (Category.assoc _ _ _).trans (congrArg (squareIsoNerve.hom ≫ ·) ?_)
    rw [← strictKanDiagramNerve_restrict G F hF]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ strictKanDiagramNerve F hF) (uliftNerve_hom_ext fun v ↦ ?_)
    refine congrArg ULift.up (ComposableArrows.ext₀ ?_)
    change op (φ ((posetSquareFunctor hx hy htx hty).obj (v.obj 0)).unop) = G.obj ⟨(v.obj 0).down⟩
    obtain ⟨⟨i, j⟩⟩ := v.obj 0
    fin_cases i <;> fin_cases j <;> rfl
  have w : F.map (homOfLE (φ.monotone hx)).op ≫ F.map (homOfLE (φ.monotone htx)).op =
      F.map (homOfLE (φ.monotone hy)).op ≫ F.map (homOfLE (φ.monotone hty)).op := by
    rw [← F.map_comp, ← F.map_comp]
    rfl
  have := hF (op (φ z))
  have := hF (op (φ x))
  have := hF (op (φ y))
  have := hF (op (φ t))
  have hG := strictSquareDiagram_eq (G ⋙ F) (homOfLE (ULift.up_le.2 (by decide)))
    (homOfLE (ULift.up_le.2 (by decide))) (homOfLE (ULift.up_le.2 (by decide)))
    (homOfLE (ULift.up_le.2 (by decide))) w
  have h' : strictKanSquareNerve (F.map (homOfLE (φ.monotone hx)).op)
      (F.map (homOfLE (φ.monotone hy)).op) (F.map (homOfLE (φ.monotone htx)).op)
      (F.map (homOfLE (φ.monotone hty)).op) w =
        posetSquare hx hy htx hty ≫ strictPresheafDiagram φ F hF := by
    rw [h]
    refine congrArg (fun q ↦ horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫ q) ?_
    have key {H H' : SquarePoset.{u} ⥤ SSet.{u}} (e : H = H') (hH : ∀ a, (H.obj a).KanComplex)
        (hH' : ∀ a, (H'.obj a).KanComplex) :
        strictKanDiagramNerve H hH = strictKanDiagramNerve H' hH' := by
      subst e
      rfl
    exact key hG _ _
  rw [← h']
  exact isPullbackSquare_strictKanSquareNerve_iff_isHomotopyCartesian w

end Poset

variable {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}
  {hG : ∀ V, (G.obj V).KanComplex}

/-- The case of open subsets of the universe lift of `X`. -/
private theorem isHomotopyCartesian_opensCongr (hs : IsSheaf (strictPresheafDiagramOfSpace G hG))
    (φ : Opens (ULift.{u + 1} X) ≃o Opens X)
    (hφ : φ = (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr) (U V : Opens (ULift.{u + 1} X)) :
    IsHomotopyCartesian
      (G.map (homOfLE (φ.monotone (le_sup_left : U ≤ U ⊔ V))).op)
      (G.map (homOfLE (φ.monotone (le_sup_right : V ≤ U ⊔ V))).op)
      (G.map (homOfLE (φ.monotone (inf_le_left : U ⊓ V ≤ U))).op)
      (G.map (homOfLE (φ.monotone (inf_le_right : U ⊓ V ≤ V))).op) := by
  subst hφ
  let S : Set (Opens (ULift.{u + 1} X)) := {W | W ≤ U ∨ W ≤ V}
  have hcov : IsCoveringSieve (U ⊔ V) S := by
    refine ⟨fun W₁ W₂ hle h ↦ h.imp hle.trans hle.trans,
      fun W h ↦ h.elim (fun h ↦ h.trans le_sup_left) fun h ↦ h.trans le_sup_right, fun p hp ↦ ?_⟩
    exact Set.mem_iUnion₂.2 (hp.elim (fun h ↦ ⟨U, .inl le_rfl, h⟩) fun h ↦ ⟨V, .inr le_rfl, h⟩)
  have h : IsPullbackSquare (posetSquare le_sup_left le_sup_right inf_le_left inf_le_right ≫
      strictPresheafDiagramOfSpace G hG) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ S) (strictPresheafDiagramOfSpace G hG)
      (le_sup_left : U ≤ U ⊔ V) le_sup_right inf_le_left inf_le_right
      (fun _ h₁ h₂ ↦ le_inf h₁ h₂) fun _ _ ↦ Iff.rfl).1 (hs _ S hcov)
  exact (isPullbackSquare_posetSquare_iff_isHomotopyCartesian _ G hG le_sup_left
    le_sup_right inf_le_left inf_le_right).1 h

/-- **Mayer–Vietoris squares.** Let `G` be a presheaf of Kan complexes on `X` whose diagram in
`spaces` is a sheaf. For all open subsets `U` and `V` the square of the restriction maps between
`G(U ∪ V)`, `G(U)`, `G(V)` and `G(U ∩ V)` is homotopy Cartesian. -/
theorem IsSheaf.isHomotopyCartesian_strict (hs : IsSheaf (strictPresheafDiagramOfSpace G hG))
    (U V : Opens X) :
    IsHomotopyCartesian
      (G.map (homOfLE le_sup_left : U ⟶ U ⊔ V).op) (G.map (homOfLE le_sup_right : V ⟶ U ⊔ V).op)
      (G.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op)
      (G.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr := ⟨_, rfl⟩
  obtain ⟨U, rfl⟩ := φ.surjective U
  obtain ⟨V, rfl⟩ := φ.surjective V
  have h := isHomotopyCartesian_opensCongr hs φ hφ U V
  have key {S T : Opens X} (hS : φ (U ⊔ V) = S) (hT : φ (U ⊓ V) = T) (h₁ : φ U ≤ S) (h₂ : φ V ≤ S)
      (h₃ : T ≤ φ U) (h₄ : T ≤ φ V) : IsHomotopyCartesian (G.map (homOfLE h₁).op)
        (G.map (homOfLE h₂).op) (G.map (homOfLE h₃).op) (G.map (homOfLE h₄).op) := by
    subst hS hT
    exact h
  exact key (map_sup φ U V) (map_inf φ U V) _ _ _ _

end

end HigherToposTheory
