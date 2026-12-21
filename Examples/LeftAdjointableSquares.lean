module

import HigherToposTheory.Chapter2.CartesianIntervalNerves
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Examples for left adjointable squares and the correspondence criterion

Positive witnesses and negative controls for HTT Definitions 7.3.1.1–7.3.1.2 and
HTT Remark 7.3.1.3:

1. **Ordinary categories (Definition 7.3.1.1)**: Using a non-equivalence Galois connection
   `qL ⊣ qR` between `Fin 2` and `Fin 3`, we build a strictly commuting square that is
   left adjointable (`goodSquare_isLeftAdjointable`), verify horizontal and vertical pasting,
   and construct a negative control (`badSquare_not_isLeftAdjointable`) that still commutes
   strictly yet fails left adjointability because the push-pull component at `1` is the
   non-invertible order morphism `1 ≤ 2` in `Fin 3`.
2. **Quasicategories and simplicial homotopies (Definition 7.3.1.2)**: On the nerves of
   `Fin 2` and `Fin 3`, we exhibit a positive homotopy square (`goodHomotopySquare_isLeftAdjointable`)
   and a negative homotopy square (`badHomotopySquare_not_isLeftAdjointable`).
3. **Correspondence criterion (Remark 7.3.1.3)**: For the Galois correspondence poset
   `Corr(qL, qR) ⟶ Δ¹` (both a Cartesian and a coCartesian fibration over `Δ¹`), we build:
   - a positive witness `PGood` preserving both Cartesian and coCartesian edges, yielding both
     an invertible correspondence comparison and a left-adjointable square;
   - a negative control `PBad` that preserves **all** Cartesian edges (so the induced
     homotopy-category square commutes via `correspondenceNatIso`), yet fails to preserve a
     coCartesian edge and therefore fails `IsLeftAdjointable`.
-/

open CategoryTheory CategoryTheory.Functor Opposite SSet
open HigherToposTheory HigherToposTheory.LeftAdjointableSquares
open scoped Simplicial

namespace LeftAdjointableSquaresExamples

noncomputable section

/-! ### Part 1: Ordinary categories (HTT Definition 7.3.1.1) -/

/-- Left adjoint `Fin 2 →o Fin 3` sending `0 ↦ 0` and `1 ↦ 1`. -/
def qLOrd : Fin 2 →o Fin 3 where
  toFun
    | 0 => 0
    | 1 => 1
  monotone' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- Right adjoint `Fin 3 →o Fin 2` sending `0 ↦ 0` and `1, 2 ↦ 1`. -/
def qROrd : Fin 3 →o Fin 2 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 1
  monotone' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

theorem galois_qL_qR (d : Fin 2) (c : Fin 3) : qLOrd d ≤ c ↔ d ≤ qROrd c := by
  fin_cases d <;> fin_cases c <;> decide

/-- The Galois adjunction `qLOrd.monotone.functor ⊣ qROrd.monotone.functor`. -/
def adjFin : qLOrd.monotone.functor ⊣ qROrd.monotone.functor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun d c ↦
        { toFun := fun f ↦ homOfLE ((galois_qL_qR d c).1 (leOfHom f))
          invFun := fun g ↦ homOfLE ((galois_qL_qR d c).2 (leOfHom g))
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Non-degeneracy: the right adjoint `qR` is not an equivalence (counit at `2` is not invertible). -/
theorem adjFin_counit_two_not_isIso : ¬ IsIso (adjFin.counit.app (2 : Fin 3)) := by
  intro h
  have hle : (2 : Fin 3) ≤ 1 := leOfHom (@CategoryTheory.inv _ _ _ _ _ h)
  exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hle

/-- Good vertical map `Fin 2 →o Fin 3`: `0 ↦ 0, 1 ↦ 1`. -/
def pGoodOrd : Fin 2 →o Fin 3 := qLOrd

/-- Bad vertical map `Fin 2 →o Fin 3`: `0 ↦ 0, 1 ↦ 2`. -/
def pBadOrd : Fin 2 →o Fin 3 where
  toFun
    | 0 => 0
    | 1 => 2
  monotone' := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

def ηGood :
    𝟭 (Fin 2) ⋙ 𝟭 (Fin 2) ≅ pGoodOrd.monotone.functor ⋙ qROrd.monotone.functor :=
  NatIso.ofComponents
    (fun d ↦ eqToIso (by fin_cases d <;> rfl))
    (fun _ ↦ Subsingleton.elim _ _)

def ηBad :
    𝟭 (Fin 2) ⋙ 𝟭 (Fin 2) ≅ pBadOrd.monotone.functor ⋙ qROrd.monotone.functor :=
  NatIso.ofComponents
    (fun d ↦ eqToIso (by fin_cases d <;> rfl))
    (fun _ ↦ Subsingleton.elim _ _)

/-- Positive witness for HTT Definition 7.3.1.1 with a non-equivalence right adjoint `qR`. -/
theorem goodSquare_isLeftAdjointable : IsLeftAdjointable ηGood := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransformation Adjunction.id adjFin]
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  fin_cases d
  · exact ⟨⟨𝟙 (0 : Fin 3), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · exact ⟨⟨𝟙 (1 : Fin 3), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Negative control for HTT Definition 7.3.1.1: `ηBad` commutes strictly and both horizontal
functors admit left adjoints, yet the push-pull component at `1` is the non-invertible arrow
`1 ⟶ 2` in `Fin 3`. -/
theorem badSquare_not_isLeftAdjointable : ¬ IsLeftAdjointable ηBad := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransformation Adjunction.id adjFin]
  intro hIso
  have hApp : IsIso ((pushPullTransformation Adjunction.id adjFin ηBad).app (1 : Fin 2)) :=
    inferInstance
  have hle : (2 : Fin 3) ≤ 1 :=
    leOfHom (@CategoryTheory.inv _ _ _ _ _ hApp)
  exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hle

/-- Vertical pasting on the positive witness. -/
theorem goodSquare_vertical_pasting :
    IsLeftAdjointable
      ((Functor.associator (𝟭 (Fin 2)) (𝟭 (Fin 2)) (𝟭 (Fin 2))).symm.trans
        ((isoWhiskerRight (Iso.refl (𝟭 (Fin 2) ⋙ 𝟭 (Fin 2))) (𝟭 (Fin 2))).trans
          ((Functor.associator (𝟭 (Fin 2)) (𝟭 (Fin 2)) (𝟭 (Fin 2))).trans
            ((isoWhiskerLeft (𝟭 (Fin 2)) ηGood).trans
              (Functor.associator (𝟭 (Fin 2)) pGoodOrd.monotone.functor
                qROrd.monotone.functor).symm)))) :=
  isLeftAdjointable_verticalComp (isLeftAdjointable_refl Adjunction.id)
    goodSquare_isLeftAdjointable

/-- Horizontal pasting on the positive witness. -/
theorem goodSquare_horizontal_pasting :
    IsLeftAdjointable
      ((Functor.associator (𝟭 (Fin 2)) (𝟭 (Fin 2)) (𝟭 (Fin 2))).trans
        ((isoWhiskerLeft (𝟭 (Fin 2)) (Iso.refl (𝟭 (Fin 2) ⋙ 𝟭 (Fin 2)))).trans
          ((Functor.associator (𝟭 (Fin 2)) (𝟭 (Fin 2)) (𝟭 (Fin 2))).symm.trans
            ((isoWhiskerRight ηGood (𝟭 (Fin 2))).trans
              (Functor.associator pGoodOrd.monotone.functor qROrd.monotone.functor
                (𝟭 (Fin 2))))))) :=
  isLeftAdjointable_horizontalComp goodSquare_isLeftAdjointable
    (isLeftAdjointable_refl Adjunction.id)

/-! ### Part 2: Quasicategories and simplicial homotopies (HTT Definition 7.3.1.2) -/

/-- A trivial simplicial homotopy witnessing equality `f = g` between maps of simplicial sets. -/
def homotopyOfEq {A B : SSet.{0}} {f g : A ⟶ B} (h : f = g) : SSet.Homotopy f g where
  h := CartesianMonoidalCategory.fst A (Δ[1] : SSet.{0}) ≫ f
  h₀ := by change SSet.ι₀ ≫ _ = f; rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  h₁ := by change SSet.ι₁ ≫ _ = g; rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, h]
  rel := by
    ext n x
    exact False.elim x.1.2

private theorem homotopyOfEq_vertexEdge_isIso {A B : SSet.{0}} [B.Quasicategory]
    {f g : A ⟶ B} (h : f = g) (x : A _⦋0⦌) :
    IsIso (SSet.HomotopyCategory.homMk (homotopyVertexEdge (homotopyOfEq h) x)) := by
  subst h
  have hEdge : (homotopyVertexEdge (homotopyOfEq (rfl : f = f)) x).edge =
      (SSet.Edge.id (f.app (op ⦋0⦌) x)).edge := by
    rw [homotopyVertexEdge_edge]
    dsimp only [homotopyOfEq]
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    change (SSet.const (X := (Δ[1] : SSet.{0})) (f.app (op ⦋0⦌) x)).app (op ⦋1⦌)
        (SSet.stdSimplex.objMk OrderHom.id) =
      B.map (SimplexCategory.σ (0 : Fin 1)).op (f.app (op ⦋0⦌) x)
    rw [SSet.const_app]
    have hSimp : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))
    rw [hSimp]
    rfl
  have hEq : homotopyVertexEdge (homotopyOfEq (rfl : f = f)) x =
      SSet.Edge.id (f.app (op ⦋0⦌) x) := SSet.Edge.ext hEdge
  rw [hEq, SSet.HomotopyCategory.homMk_id]
  infer_instance

theorem nerve_good_comm :
    nerveMap (𝟭 (Fin 2)) ≫ nerveMap (𝟭 (Fin 2)) =
      nerveMap pGoodOrd.monotone.functor ≫ nerveMap qROrd.monotone.functor := by
  have hF : (𝟭 (Fin 2) ⋙ 𝟭 (Fin 2)) = pGoodOrd.monotone.functor ⋙ qROrd.monotone.functor :=
    CategoryTheory.Functor.ext (fun d ↦ by fin_cases d <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  change nerveMap (𝟭 (Fin 2) ⋙ 𝟭 (Fin 2)) = nerveMap (pGoodOrd.monotone.functor ⋙ qROrd.monotone.functor)
  rw [hF]

theorem nerve_bad_comm :
    nerveMap (𝟭 (Fin 2)) ≫ nerveMap (𝟭 (Fin 2)) =
      nerveMap pBadOrd.monotone.functor ≫ nerveMap qROrd.monotone.functor := by
  have hF : (𝟭 (Fin 2) ⋙ 𝟭 (Fin 2)) = pBadOrd.monotone.functor ⋙ qROrd.monotone.functor :=
    CategoryTheory.Functor.ext (fun d ↦ by fin_cases d <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  change nerveMap (𝟭 (Fin 2) ⋙ 𝟭 (Fin 2)) = nerveMap (pBadOrd.monotone.functor ⋙ qROrd.monotone.functor)
  rw [hF]

private def nerveHomotopyEquiv (C : Type) [SmallCategory C] : (nerve C).HomotopyCategory ≌ C :=
  Cat.equivOfIso (asIso (CategoryTheory.nerveAdjunction.counit.app (Cat.of C)))

private def fin2HomotopyEquiv : (nerve (Fin 2)).HomotopyCategory ≌ Fin 2 :=
  nerveHomotopyEquiv (Fin 2)

private def fin3HomotopyEquiv : (nerve (Fin 3)).HomotopyCategory ≌ Fin 3 :=
  nerveHomotopyEquiv (Fin 3)

private theorem nerveHomotopyEquiv_naturality {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) :
    SSet.mapHomotopyCategory (nerveMap F) ⋙ (nerveHomotopyEquiv D).functor =
      (nerveHomotopyEquiv C).functor ⋙ F :=
  congrArg Cat.Hom.toFunctor (CategoryTheory.nerveAdjunction.counit.naturality F.toCatHom)

/-- Lift `adjFin` to an adjunction between homotopy categories of nerves. -/
private def adjNerveFin :
    SSet.mapHomotopyCategory (nerveMap qLOrd.monotone.functor) ⊣
      SSet.mapHomotopyCategory (nerveMap qROrd.monotone.functor) := by
  let adjBase := (fin2HomotopyEquiv.toAdjunction.comp adjFin).comp fin3HomotopyEquiv.symm.toAdjunction
  have hL : fin2HomotopyEquiv.functor ⋙ qLOrd.monotone.functor ⋙ fin3HomotopyEquiv.inverse ≅
      SSet.mapHomotopyCategory (nerveMap qLOrd.monotone.functor) :=
    (Functor.associator _ _ _).symm.trans
      ((isoWhiskerRight (eqToIso (nerveHomotopyEquiv_naturality qLOrd.monotone.functor).symm)
          fin3HomotopyEquiv.inverse).trans
        ((Functor.associator _ _ _).trans
          ((isoWhiskerLeft _ fin3HomotopyEquiv.unitIso.symm).trans (Functor.rightUnitor _))))
  have hR : fin3HomotopyEquiv.functor ⋙ qROrd.monotone.functor ⋙ fin2HomotopyEquiv.inverse ≅
      SSet.mapHomotopyCategory (nerveMap qROrd.monotone.functor) :=
    (Functor.associator _ _ _).symm.trans
      ((isoWhiskerRight (eqToIso (nerveHomotopyEquiv_naturality qROrd.monotone.functor).symm)
          fin2HomotopyEquiv.inverse).trans
        ((Functor.associator _ _ _).trans
          ((isoWhiskerLeft _ fin2HomotopyEquiv.unitIso.symm).trans (Functor.rightUnitor _))))
  exact (adjBase.ofNatIsoLeft ((Functor.associator _ _ _).trans hL)).ofNatIsoRight hR

/-- Positive witness for HTT Definition 7.3.1.2 (`IsLeftAdjointableHomotopySquare`) on nerves of
`Fin 2` and `Fin 3`. -/
theorem goodHomotopySquare_isLeftAdjointable :
    IsLeftAdjointableHomotopySquare (homotopyOfEq nerve_good_comm)
      (homotopyOfEq_vertexEdge_isIso nerve_good_comm) := by
  unfold IsLeftAdjointableHomotopySquare IsLeftAdjointableSquare
  have hIdL : SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) = 𝟭 _ := by
    have h1 : nerveMap (𝟭 (Fin 2)) = 𝟙 (nerve (Fin 2)) := rfl
    rw [h1]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id (nerve (Fin 2)))
  let adjId : SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⊣
      SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) :=
    Adjunction.id.ofNatIsoLeft (eqToIso hIdL.symm) |>.ofNatIsoRight (eqToIso hIdL.symm)
  let η : SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⋙
        SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ≅
      SSet.mapHomotopyCategory (nerveMap pGoodOrd.monotone.functor) ⋙
        SSet.mapHomotopyCategory (nerveMap qROrd.monotone.functor) :=
    (eqToIso (mapHomotopyCategory_comp_eq _ _)).symm.trans
      ((homotopyCategoryNatIsoOfEquivalenceHomotopy (homotopyOfEq nerve_good_comm)
        (homotopyOfEq_vertexEdge_isIso nerve_good_comm)).trans
        (eqToIso (mapHomotopyCategory_comp_eq _ _)))
  change IsLeftAdjointable η
  rw [isLeftAdjointable_iff_isIso_pushPullTransformation adjId adjNerveFin]
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  have hIsoF : IsIso (fin3HomotopyEquiv.functor.map
      ((pushPullTransformation adjId adjNerveFin η).app d)) := by
    have hObj :
        fin3HomotopyEquiv.functor.obj
            ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⋙
              SSet.mapHomotopyCategory (nerveMap qLOrd.monotone.functor)).obj d) =
          fin3HomotopyEquiv.functor.obj
            ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⋙
              SSet.mapHomotopyCategory (nerveMap pGoodOrd.monotone.functor)).obj d) := by
      have h1 := Functor.congr_obj (nerveHomotopyEquiv_naturality qLOrd.monotone.functor)
        ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2)))).obj d)
      have h2 := Functor.congr_obj (nerveHomotopyEquiv_naturality pGoodOrd.monotone.functor)
        ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2)))).obj d)
      dsimp only [fin3HomotopyEquiv, Functor.comp_obj] at h1 h2 ⊢
      rw [h1, h2]
      generalize (nerveHomotopyEquiv (Fin 2)).functor.obj
        ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2)))).obj d) = x
      fin_cases x <;> rfl
    cases hObj
    exact ⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact isIso_of_reflects_iso _ fin3HomotopyEquiv.functor

/-- Negative control for HTT Definition 7.3.1.2 (`¬ IsLeftAdjointableHomotopySquare`) on nerves
of `Fin 2` and `Fin 3`. -/
theorem badHomotopySquare_not_isLeftAdjointable :
    ¬ IsLeftAdjointableHomotopySquare (homotopyOfEq nerve_bad_comm)
      (homotopyOfEq_vertexEdge_isIso nerve_bad_comm) := by
  unfold IsLeftAdjointableHomotopySquare IsLeftAdjointableSquare
  have hIdL : SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) = 𝟭 _ := by
    have h1 : nerveMap (𝟭 (Fin 2)) = 𝟙 (nerve (Fin 2)) := rfl
    rw [h1]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id (nerve (Fin 2)))
  let adjId : SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⊣
      SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) :=
    Adjunction.id.ofNatIsoLeft (eqToIso hIdL.symm) |>.ofNatIsoRight (eqToIso hIdL.symm)
  let η : SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⋙
        SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ≅
      SSet.mapHomotopyCategory (nerveMap pBadOrd.monotone.functor) ⋙
        SSet.mapHomotopyCategory (nerveMap qROrd.monotone.functor) :=
    (eqToIso (mapHomotopyCategory_comp_eq _ _)).symm.trans
      ((homotopyCategoryNatIsoOfEquivalenceHomotopy (homotopyOfEq nerve_bad_comm)
        (homotopyOfEq_vertexEdge_isIso nerve_bad_comm)).trans
        (eqToIso (mapHomotopyCategory_comp_eq _ _)))
  change ¬ IsLeftAdjointable η
  rw [isLeftAdjointable_iff_isIso_pushPullTransformation adjId adjNerveFin]
  intro hIso
  let d1 : (nerve (Fin 2)).HomotopyCategory := fin2HomotopyEquiv.inverse.obj (1 : Fin 2)
  have hd1 : fin2HomotopyEquiv.functor.obj d1 = (1 : Fin 2) :=
    le_antisymm (leOfHom (fin2HomotopyEquiv.counitIso.app (1 : Fin 2)).hom)
      (leOfHom (fin2HomotopyEquiv.counitIso.app (1 : Fin 2)).inv)
  have hApp : IsIso ((pushPullTransformation adjId adjNerveFin η).app d1) := inferInstance
  have hMap : IsIso (fin3HomotopyEquiv.functor.map
      ((pushPullTransformation adjId adjNerveFin η).app d1)) := inferInstance
  have hId1 : fin2HomotopyEquiv.functor.obj
      ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2)))).obj d1) = (1 : Fin 2) := by
    have hi := Functor.congr_obj (nerveHomotopyEquiv_naturality (𝟭 (Fin 2))) d1
    dsimp only [Functor.comp_obj, Functor.id_obj] at hi
    exact hi.trans hd1
  have hSrc :
      fin3HomotopyEquiv.functor.obj
          ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⋙
            SSet.mapHomotopyCategory (nerveMap qLOrd.monotone.functor)).obj d1) = (1 : Fin 3) := by
    have h1 := Functor.congr_obj (nerveHomotopyEquiv_naturality qLOrd.monotone.functor)
      ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2)))).obj d1)
    dsimp only [Functor.comp_obj] at h1
    exact h1.trans (congrArg qLOrd.monotone.functor.obj hId1)
  have hTgt :
      fin3HomotopyEquiv.functor.obj
          ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2))) ⋙
            SSet.mapHomotopyCategory (nerveMap pBadOrd.monotone.functor)).obj d1) = (2 : Fin 3) := by
    have h1 := Functor.congr_obj (nerveHomotopyEquiv_naturality pBadOrd.monotone.functor)
      ((SSet.mapHomotopyCategory (nerveMap (𝟭 (Fin 2)))).obj d1)
    dsimp only [Functor.comp_obj] at h1
    exact h1.trans (congrArg pBadOrd.monotone.functor.obj hId1)
  have hle : (2 : Fin 3) ≤ 1 := by
    have h := leOfHom (@CategoryTheory.inv _ _ _ _ _ hMap)
    rwa [hSrc, hTgt] at h
  exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hle

/-! ### Part 3: Correspondence criterion (HTT Remark 7.3.1.3) -/

/-- The correspondence poset associated to a Galois connection `L ⊣ R` between posets `D` and `C`:
its elements are `D ⊕ C`, with `inl d ≤ inr c ↔ L d ≤ c`. -/
structure GaloisCorr {D C : Type} [PartialOrder D] [PartialOrder C]
    (L : D →o C) (R : C →o D) (hAdj : ∀ d c, L d ≤ c ↔ d ≤ R c) where
  val : D ⊕ C

namespace GaloisCorr

variable {D C : Type} [PartialOrder D] [PartialOrder C]
  {L : D →o C} {R : C →o D} {hAdj : ∀ d c, L d ≤ c ↔ d ≤ R c}

def le (x y : GaloisCorr L R hAdj) : Prop :=
  match x.val, y.val with
  | Sum.inl d₁, Sum.inl d₂ => d₁ ≤ d₂
  | Sum.inr c₁, Sum.inr c₂ => c₁ ≤ c₂
  | Sum.inl d, Sum.inr c => L d ≤ c
  | Sum.inr _, Sum.inl _ => False

instance : PartialOrder (GaloisCorr L R hAdj) where
  le := le
  le_refl x := by cases x with | mk v => cases v <;> exact le_rfl
  le_trans x y z hxy hyz := by
    cases x with | mk vx =>
    cases y with | mk vy =>
    cases z with | mk vz =>
    cases vx <;> cases vy <;> cases vz
    · exact le_trans hxy hyz
    · exact le_trans (L.monotone hxy) hyz
    · exact False.elim hyz
    · exact le_trans hxy hyz
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x with | mk vx =>
    cases y with | mk vy =>
    cases vx <;> cases vy
    · exact congrArg GaloisCorr.mk (congrArg Sum.inl (le_antisymm hxy hyx))
    · exact False.elim hyx
    · exact False.elim hxy
    · exact congrArg GaloisCorr.mk (congrArg Sum.inr (le_antisymm hxy hyx))

/-- Projection `GaloisCorr L R hAdj →o ULift (Fin 2)` sending `inl _` to `0` and `inr _` to `1`. -/
def proj : GaloisCorr L R hAdj →o ULift.{0} (Fin 2) where
  toFun x := match x.val with
    | Sum.inl _ => ULift.up 0
    | Sum.inr _ => ULift.up 1
  monotone' := by
    intro x y hxy
    cases x with | mk vx =>
    cases y with | mk vy =>
    cases vx <;> cases vy
    · exact le_rfl
    · change (0 : Fin 2) ≤ 1; decide
    · exact False.elim hxy
    · exact le_rfl

/-- The simplicial correspondence map `nerve (GaloisCorr L R hAdj) ⟶ Δ[1]`. -/
def mapToInterval : nerve (GaloisCorr L R hAdj) ⟶ (Δ[1] : SSet.{0}) :=
  nerveMap (proj (hAdj := hAdj)).monotone.functor ≫ (stdSimplex.isoNerve.{0} 1).inv

theorem isCartesianFibration_mapToInterval :
    IsCartesianFibration (mapToInterval (hAdj := hAdj)) := by
  have hFib : (proj (hAdj := hAdj)).monotone.functor.IsFibered := by
    apply isFibered_orderHom_of_exists_greatest
    intro b k hk
    cases b with | mk vb =>
    cases k with | up kv =>
    fin_cases kv
    · cases vb with
      | inl d =>
          refine ⟨⟨Sum.inl d⟩, le_rfl, rfl, fun x hxb _ ↦ ?_⟩
          cases x with | mk vx =>
          cases vx with
          | inl d' => exact hxb
          | inr _ => exact False.elim hxb
      | inr c =>
          refine ⟨⟨Sum.inl (R c)⟩, (hAdj (R c) c).2 le_rfl, rfl, fun x hxb hfx ↦ ?_⟩
          cases x with | mk vx =>
          cases vx with
          | inl d' => exact (hAdj d' c).1 hxb
          | inr _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hfx)
    · cases vb with
      | inl _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hk)
      | inr c =>
          refine ⟨⟨Sum.inr c⟩, le_rfl, rfl, fun x hxb _ ↦ hxb⟩
  have hCart : IsCartesianFibration (nerveMap (proj (hAdj := hAdj)).monotone.functor) :=
    (isCartesianFibration_nerveMap_iff_isFibered _).2 hFib
  exact isCartesianFibration_comp hCart (isCartesianFibration_of_isIso _)

theorem isCocartesianFibration_mapToInterval :
    IsCocartesianFibration (mapToInterval (hAdj := hAdj)) := by
  have hOpFib : (proj (hAdj := hAdj)).monotone.functor.op.IsFibered := by
    apply Functor.IsFibered.of_exists_isStronglyCartesian
    intro bOp kOp g
    cases bOp with | op b =>
    cases kOp with | op k =>
    have hk : proj b ≤ k := leOfHom g.unop
    cases b with | mk vb =>
    cases k with | up kv =>
    fin_cases kv
    · cases vb with
      | inl d =>
          refine ⟨op ⟨Sum.inl d⟩, (homOfLE (le_rfl : (⟨Sum.inl d⟩ : GaloisCorr L R hAdj) ≤ ⟨Sum.inl d⟩)).op,
            ?_⟩
          refine { toIsHomLift := ?_, universal_property' := ?_ }
          · have e : g = (proj (hAdj := hAdj)).monotone.functor.op.map (𝟙 _) :=
              Subsingleton.elim _ _
            rw [e]
            exact IsHomLift.map _ _
          · intro xOp g' φ _
            cases xOp with | op x =>
            have hφ : (⟨Sum.inl d⟩ : GaloisCorr L R hAdj) ≤ x := leOfHom φ.unop
            refine ⟨(homOfLE hφ).op, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
            have e : g' = (proj (hAdj := hAdj)).monotone.functor.op.map (homOfLE hφ).op :=
              Subsingleton.elim _ _
            rw [e]
            exact IsHomLift.map _ _
      | inr _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hk)
    · cases vb with
      | inl d =>
          let φ0 : (⟨Sum.inl d⟩ : GaloisCorr L R hAdj) ⟶ ⟨Sum.inr (L d)⟩ := homOfLE le_rfl
          refine ⟨op ⟨Sum.inr (L d)⟩, φ0.op, ?_⟩
          refine { toIsHomLift := ?_, universal_property' := ?_ }
          · have e : g = (proj (hAdj := hAdj)).monotone.functor.op.map φ0.op :=
              Subsingleton.elim _ _
            rw [e]
            exact IsHomLift.map _ _
          · intro xOp g' φ _
            cases xOp with | op x =>
            have hφ : (⟨Sum.inl d⟩ : GaloisCorr L R hAdj) ≤ x := leOfHom φ.unop
            have hgx : ULift.up (1 : Fin 2) ≤ proj x := leOfHom g'.unop
            have hLift : (⟨Sum.inr (L d)⟩ : GaloisCorr L R hAdj) ≤ x := by
              cases x with | mk vx =>
              cases vx with
              | inl _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hgx)
              | inr c => exact hφ
            refine ⟨(homOfLE hLift).op, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
            have e : g' = (proj (hAdj := hAdj)).monotone.functor.op.map (homOfLE hLift).op :=
              Subsingleton.elim _ _
            rw [e]
            exact IsHomLift.map _ _
      | inr c =>
          refine ⟨op ⟨Sum.inr c⟩, (homOfLE (le_rfl : (⟨Sum.inr c⟩ : GaloisCorr L R hAdj) ≤ ⟨Sum.inr c⟩)).op,
            ?_⟩
          refine { toIsHomLift := ?_, universal_property' := ?_ }
          · have e : g = (proj (hAdj := hAdj)).monotone.functor.op.map (𝟙 _) :=
              Subsingleton.elim _ _
            rw [e]
            exact IsHomLift.map _ _
          · intro xOp g' φ _
            cases xOp with | op x =>
            have hφ : (⟨Sum.inr c⟩ : GaloisCorr L R hAdj) ≤ x := leOfHom φ.unop
            refine ⟨(homOfLE hφ).op, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
            have e : g' = (proj (hAdj := hAdj)).monotone.functor.op.map (homOfLE hφ).op :=
              Subsingleton.elim _ _
            rw [e]
            exact IsHomLift.map _ _
  have hOpCart : IsCartesianFibration (nerveMap (proj (hAdj := hAdj)).monotone.functor.op) :=
    (isCartesianFibration_nerveMap_iff_isFibered _).2 hOpFib
  -- Transfer across `nerveOpIso` and `stdSimplex.isoNerve 1`.
  have hOpEq :
      SSet.opFunctor.map (mapToInterval (hAdj := hAdj)) =
        (nerveOpIso _).inv ≫
          nerveMap (proj (hAdj := hAdj)).monotone.functor.op ≫
          (nerveOpIso _).hom ≫
          SSet.opFunctor.map (stdSimplex.isoNerve.{0} 1).inv := by
    rw [mapToInterval, CategoryTheory.Functor.map_comp]
    have hNat : (nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op ≫
        (nerveOpIso _).hom = SSet.opFunctor.map (nerveMap (proj (hAdj := hAdj)).monotone.functor) := by
      rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
    rw [← hNat, Category.assoc, Category.assoc]
  rw [show IsCocartesianFibration (mapToInterval (hAdj := hAdj)) ↔
      IsCartesianFibration (SSet.opFunctor.map (mapToInterval (hAdj := hAdj))) from Iff.rfl, hOpEq]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
    (isCartesianFibration_comp hOpCart
      (isCartesianFibration_comp (isCartesianFibration_of_isIso _) (isCartesianFibration_of_isIso _)))

/-- Characterization of Cartesian edges in `nerve (GaloisCorr L R hAdj)` over `Δ[1]`. -/
theorem isCartesianEdge_mapToInterval_iff (e : (Δ[1] : SSet.{0}) ⟶ nerve (GaloisCorr L R hAdj)) :
    IsCartesianEdge (mapToInterval (hAdj := hAdj)) e ↔
      ∀ x : GaloisCorr L R hAdj,
        x ≤ (SSet.yonedaEquiv e).right →
        proj x ≤ proj (SSet.yonedaEquiv e).left →
        x ≤ (SSet.yonedaEquiv e).left := by
  have hIso : IsCartesianEdge (mapToInterval (hAdj := hAdj)) e ↔
      IsCartesianEdge (nerveMap (proj (hAdj := hAdj)).monotone.functor) e := by
    constructor
    · intro he
      have h := isCartesianEdge_comp (mapToInterval (hAdj := hAdj)) (stdSimplex.isoNerve.{0} 1).hom e
        he (isCartesianEdge_of_isIso _ _)
      rwa [mapToInterval, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    · intro he
      exact isCartesianEdge_comp (nerveMap (proj (hAdj := hAdj)).monotone.functor)
        (stdSimplex.isoNerve.{0} 1).inv e he (isCartesianEdge_of_isIso _ _)
  rw [hIso, isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom]
  have hle : (SSet.yonedaEquiv e).left ≤ (SSet.yonedaEquiv e).right :=
    leOfHom (SSet.yonedaEquiv e).hom
  have hEq : (SSet.yonedaEquiv e).hom = homOfLE hle := Subsingleton.elim _ _
  rw [hEq]
  exact isStronglyCartesian_orderHom_iff (proj (hAdj := hAdj)) hle

/-- Characterization of coCartesian edges in `nerve (GaloisCorr L R hAdj)` over `Δ[1]`. -/
theorem isCocartesianEdge_mapToInterval_iff (e : (Δ[1] : SSet.{0}) ⟶ nerve (GaloisCorr L R hAdj)) :
    IsCocartesianEdge (mapToInterval (hAdj := hAdj)) e ↔
      ∀ y : GaloisCorr L R hAdj,
        (SSet.yonedaEquiv e).left ≤ y →
        proj (SSet.yonedaEquiv e).right ≤ proj y →
        (SSet.yonedaEquiv e).right ≤ y := by
  let j := stdSimplex.isoNerve.{0} 1
  let eOp := LeanFormalizations.Quasicategories.opEdgeMap e ≫ (nerveOpIso _).inv
  have hOpEq :
      SSet.opFunctor.map (mapToInterval (hAdj := hAdj)) =
        (nerveOpIso _).inv ≫
          nerveMap (proj (hAdj := hAdj)).monotone.functor.op ≫
          (nerveOpIso _).hom ≫ SSet.opFunctor.map j.inv := by
    rw [mapToInterval, CategoryTheory.Functor.map_comp]
    have hNat : (nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op ≫
        (nerveOpIso _).hom = SSet.opFunctor.map (nerveMap (proj (hAdj := hAdj)).monotone.functor) := by
      rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
    rw [← hNat, Category.assoc, Category.assoc]
  have hTransfer :
      IsCocartesianEdge (mapToInterval (hAdj := hAdj)) e ↔
        IsCartesianEdge (nerveMap (proj (hAdj := hAdj)).monotone.functor.op) eOp := by
    change IsCartesianEdge (SSet.opFunctor.map (mapToInterval (hAdj := hAdj)))
      (LeanFormalizations.Quasicategories.opEdgeMap e) ↔ _
    rw [hOpEq]
    constructor
    · intro h
      have h1 := isCartesianEdge_comp
        ((nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op ≫
          (nerveOpIso _).hom ≫ SSet.opFunctor.map j.inv)
        (SSet.opFunctor.map j.hom ≫ (nerveOpIso _).inv)
        (LeanFormalizations.Quasicategories.opEdgeMap e) h (isCartesianEdge_of_isIso _ _)
      have hSimp :
          ((nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op ≫
            (nerveOpIso _).hom ≫ SSet.opFunctor.map j.inv) ≫
            (SSet.opFunctor.map j.hom ≫ (nerveOpIso _).inv) =
          (nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op := by
        simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      rw [hSimp] at h1
      have hPb : IsPullback (nerveOpIso (GaloisCorr L R hAdj)).hom
          (nerveMap (proj (hAdj := hAdj)).monotone.functor.op)
          ((nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      have hRes := isCartesianEdge_of_isPullback hPb eOp
        (by
          dsimp only [eOp]
          rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      exact hRes
    · intro h
      have h1 := isCartesianEdge_comp (nerveOpIso _).inv
        (nerveMap (proj (hAdj := hAdj)).monotone.functor.op)
        (LeanFormalizations.Quasicategories.opEdgeMap e) (isCartesianEdge_of_isIso _ _) h
      have h2 := isCartesianEdge_comp
        ((nerveOpIso _).inv ≫ nerveMap (proj (hAdj := hAdj)).monotone.functor.op)
        ((nerveOpIso _).hom ≫ SSet.opFunctor.map j.inv)
        (LeanFormalizations.Quasicategories.opEdgeMap e) h1 (isCartesianEdge_of_isIso _ _)
      simpa only [Category.assoc] using h2
  rw [hTransfer, isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom]
  have hOpLeft : (SSet.yonedaEquiv eOp).left = op (SSet.yonedaEquiv e).right := by
    have h1 := nerveOpIso_inv_app (GaloisCorr L R hAdj) (SSet.yonedaEquiv e)
    have h2 : SSet.yonedaEquiv eOp = reverseNerveChain (GaloisCorr L R hAdj) (SSet.yonedaEquiv e) := by
      dsimp only [eOp]
      rw [SSet.yonedaEquiv_comp]
      have hY : SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap e) =
          SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
        dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
        rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map]
        congr 1
        have hId1 : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := by
          ext i; fin_cases i <;> rfl
        rw [hId1]
        rfl
      rw [hY]
      exact h1
    rw [h2]
    rfl
  have hOpRight : (SSet.yonedaEquiv eOp).right = op (SSet.yonedaEquiv e).left := by
    have h1 := nerveOpIso_inv_app (GaloisCorr L R hAdj) (SSet.yonedaEquiv e)
    have h2 : SSet.yonedaEquiv eOp = reverseNerveChain (GaloisCorr L R hAdj) (SSet.yonedaEquiv e) := by
      dsimp only [eOp]
      rw [SSet.yonedaEquiv_comp]
      have hY : SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap e) =
          SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
        dsimp only [LeanFormalizations.Quasicategories.opEdgeMap]
        rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map]
        congr 1
        have hId1 : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := by
          ext i; fin_cases i <;> rfl
        rw [hId1]
        rfl
      rw [hY]
      exact h1
    rw [h2]
    rfl
  constructor
  · intro hSC y hly hpy
    let g' : (proj (hAdj := hAdj)).monotone.functor.op.obj (op y) ⟶
        (proj (hAdj := hAdj)).monotone.functor.op.obj (SSet.yonedaEquiv eOp).left :=
      (homOfLE (by rw [hOpLeft]; exact hpy : proj (SSet.yonedaEquiv eOp).left.unop ≤ proj y)).op
    let φ' : op y ⟶ (SSet.yonedaEquiv eOp).right :=
      (homOfLE (by rw [hOpRight]; exact hly : (SSet.yonedaEquiv eOp).right.unop ≤ y)).op
    have hLift : (proj (hAdj := hAdj)).monotone.functor.op.IsHomLift
        (g' ≫ (proj (hAdj := hAdj)).monotone.functor.op.map (SSet.yonedaEquiv eOp).hom) φ' := by
      have e' : g' ≫ (proj (hAdj := hAdj)).monotone.functor.op.map (SSet.yonedaEquiv eOp).hom =
          (proj (hAdj := hAdj)).monotone.functor.op.map φ' := Subsingleton.elim _ _
      rw [e']
      exact IsHomLift.map _ _
    obtain ⟨χ, _, _⟩ := hSC.universal_property' g' φ'
    have hle : (SSet.yonedaEquiv eOp).left.unop ≤ y := leOfHom χ.unop
    rwa [hOpLeft] at hle
  · intro hMin
    refine { toIsHomLift := IsHomLift.map _ _, universal_property' := ?_ }
    intro yOp g' φ' _
    cases yOp with | op y =>
    have hly : (SSet.yonedaEquiv e).left ≤ y := by
      have h := leOfHom φ'.unop
      rwa [hOpRight] at h
    have hpy : proj (SSet.yonedaEquiv e).right ≤ proj y := by
      have h := leOfHom g'.unop
      rwa [hOpLeft] at h
    have hry : (SSet.yonedaEquiv eOp).left.unop ≤ y := by
      rw [hOpLeft]
      exact hMin y hly hpy
    refine ⟨(homOfLE hry).op, ⟨?_, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
    have e' : g' = (proj (hAdj := hAdj)).monotone.functor.op.map (homOfLE hry).op :=
      Subsingleton.elim _ _
    rw [e']
    exact IsHomLift.map _ _

end GaloisCorr

/-- Identity order morphism on `Fin 2`. -/
def idFin2Ord : Fin 2 →o Fin 2 := ⟨id, fun _ _ h ↦ h⟩

theorem galois_id_fin2 (d c : Fin 2) : idFin2Ord d ≤ c ↔ d ≤ idFin2Ord c := Iff.rfl

/-- Source correspondence `M'`: `id ⊣ id` on `Fin 2`. -/
abbrev CorrId := GaloisCorr idFin2Ord idFin2Ord galois_id_fin2

/-- Target correspondence `M`: `qLOrd ⊣ qROrd` between `Fin 2` and `Fin 3`. -/
abbrev CorrFin := GaloisCorr qLOrd qROrd galois_qL_qR

/-- Good correspondence morphism `PGood : CorrId →o CorrFin` induced by `p_* = id`, `p'_* = pGoodOrd`. -/
def corrMapGood : CorrId →o CorrFin where
  toFun x := match x.val with
    | Sum.inl d => ⟨Sum.inl d⟩
    | Sum.inr c => ⟨Sum.inr (pGoodOrd c)⟩
  monotone' := by
    intro x y hxy
    cases x with | mk vx =>
    cases y with | mk vy =>
    cases vx <;> cases vy
    · exact hxy
    · exact qLOrd.monotone hxy
    · exact False.elim hxy
    · exact pGoodOrd.monotone hxy

/-- Bad correspondence morphism `PBad : CorrId →o CorrFin` induced by `p_* = id`, `p'_* = pBadOrd`. -/
def corrMapBad : CorrId →o CorrFin where
  toFun x := match x.val with
    | Sum.inl d => ⟨Sum.inl d⟩
    | Sum.inr c => ⟨Sum.inr (pBadOrd c)⟩
  monotone' := by
    intro x y hxy
    cases x with | mk vx =>
    cases y with | mk vy =>
    cases vx with
    | inl dx =>
      cases vy with
      | inl dy => exact hxy
      | inr cy =>
        change qLOrd dx ≤ pBadOrd cy
        have h : dx ≤ cy := hxy
        fin_cases dx <;> fin_cases cy <;> simp_all [qLOrd, pBadOrd] <;> decide
    | inr cx =>
      cases vy with
      | inl _ => exact False.elim hxy
      | inr cy => exact pBadOrd.monotone hxy

def fCorr : nerve CorrFin ⟶ (Δ[1] : SSet.{0}) := GaloisCorr.mapToInterval
def PGood : nerve CorrId ⟶ nerve CorrFin := nerveMap corrMapGood.monotone.functor
def PBad : nerve CorrId ⟶ nerve CorrFin := nerveMap corrMapBad.monotone.functor

theorem PGood_comp_fCorr : PGood ≫ fCorr = GaloisCorr.mapToInterval := by
  dsimp only [PGood, fCorr, GaloisCorr.mapToInterval]
  rw [← Category.assoc]
  have hF : corrMapGood.monotone.functor ⋙ GaloisCorr.proj.monotone.functor =
      GaloisCorr.proj.monotone.functor :=
    CategoryTheory.Functor.ext (fun x ↦ by cases x with | mk v => cases v <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  change nerveMap (corrMapGood.monotone.functor ⋙ GaloisCorr.proj.monotone.functor) ≫ _ = _
  rw [hF]

theorem PBad_comp_fCorr : PBad ≫ fCorr = GaloisCorr.mapToInterval := by
  dsimp only [PBad, fCorr, GaloisCorr.mapToInterval]
  rw [← Category.assoc]
  have hF : corrMapBad.monotone.functor ⋙ GaloisCorr.proj.monotone.functor =
      GaloisCorr.proj.monotone.functor :=
    CategoryTheory.Functor.ext (fun x ↦ by cases x with | mk v => cases v <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  change nerveMap (corrMapBad.monotone.functor ⋙ GaloisCorr.proj.monotone.functor) ≫ _ = _
  rw [hF]

theorem hfCorr : IsCartesianFibration fCorr := GaloisCorr.isCartesianFibration_mapToInterval
theorem hcfCorr : IsCocartesianFibration fCorr := GaloisCorr.isCocartesianFibration_mapToInterval

theorem hfGood : IsCartesianFibration (PGood ≫ fCorr) := by
  rw [PGood_comp_fCorr]; exact GaloisCorr.isCartesianFibration_mapToInterval

theorem hcfGood : IsCocartesianFibration (PGood ≫ fCorr) := by
  rw [PGood_comp_fCorr]; exact GaloisCorr.isCocartesianFibration_mapToInterval

theorem hfBad : IsCartesianFibration (PBad ≫ fCorr) := by
  rw [PBad_comp_fCorr]; exact GaloisCorr.isCartesianFibration_mapToInterval

theorem hcfBad : IsCocartesianFibration (PBad ≫ fCorr) := by
  rw [PBad_comp_fCorr]; exact GaloisCorr.isCocartesianFibration_mapToInterval

/-- `PGood` preserves all Cartesian edges. -/
theorem PGood_preserves_cartesian :
    ∀ e' : (Δ[1] : SSet.{0}) ⟶ nerve CorrId,
      IsCartesianEdge (PGood ≫ fCorr) e' → IsCartesianEdge fCorr (e' ≫ PGood) := by
  intro e' he'
  rw [PGood_comp_fCorr, GaloisCorr.isCartesianEdge_mapToInterval_iff] at he'
  dsimp only [fCorr]
  rw [GaloisCorr.isCartesianEdge_mapToInterval_iff]
  intro x hxr hxl
  have hLeft : (SSet.yonedaEquiv (e' ≫ PGood)).left = corrMapGood (SSet.yonedaEquiv e').left := rfl
  have hRight : (SSet.yonedaEquiv (e' ≫ PGood)).right = corrMapGood (SSet.yonedaEquiv e').right := rfl
  rw [hLeft] at hxl ⊢
  rw [hRight] at hxr
  cases hl : (SSet.yonedaEquiv e').left with | mk vl =>
  cases hr : (SSet.yonedaEquiv e').right with | mk vr =>
  cases x with | mk vx =>
  rw [hl, hr] at he'
  rw [hl] at hxl
  rw [hr] at hxr
  cases vl with
  | inl dl =>
    cases vr with
    | inl dr =>
      cases vx with
      | inl dx => exact he' ⟨Sum.inl dx⟩ hxr le_rfl
      | inr _ => exact False.elim hxr
    | inr cr =>
      cases vx with
      | inl dx =>
        have hqp : qROrd (pGoodOrd cr) = cr := by fin_cases cr <;> rfl
        have hdx : dx ≤ cr := hqp ▸ (galois_qL_qR dx (pGoodOrd cr)).1 hxr
        exact he' ⟨Sum.inl dx⟩ hdx le_rfl
      | inr _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hxl)
  | inr cl =>
    cases vr with
    | inl _ =>
      have hle := leOfHom (SSet.yonedaEquiv e').hom
      rw [hl, hr] at hle; exact False.elim hle
    | inr cr =>
      have hle : (⟨Sum.inr cr⟩ : CorrId) ≤ ⟨Sum.inr cl⟩ := he' ⟨Sum.inr cr⟩ le_rfl le_rfl
      have hcr : cl = cr := le_antisymm (by
        have h := leOfHom (SSet.yonedaEquiv e').hom; rw [hl, hr] at h; exact h) hle
      subst hcr
      exact hxr

/-- `PGood` preserves all coCartesian edges. -/
theorem PGood_preserves_cocartesian :
    ∀ e' : (Δ[1] : SSet.{0}) ⟶ nerve CorrId,
      IsCocartesianEdge (PGood ≫ fCorr) e' → IsCocartesianEdge fCorr (e' ≫ PGood) := by
  intro e' he'
  rw [PGood_comp_fCorr, GaloisCorr.isCocartesianEdge_mapToInterval_iff] at he'
  dsimp only [fCorr]
  rw [GaloisCorr.isCocartesianEdge_mapToInterval_iff]
  intro y hly hry
  have hLeft : (SSet.yonedaEquiv (e' ≫ PGood)).left = corrMapGood (SSet.yonedaEquiv e').left := rfl
  have hRight : (SSet.yonedaEquiv (e' ≫ PGood)).right = corrMapGood (SSet.yonedaEquiv e').right := rfl
  rw [hLeft] at hly
  rw [hRight] at hry ⊢
  cases hl : (SSet.yonedaEquiv e').left with | mk vl =>
  cases hr : (SSet.yonedaEquiv e').right with | mk vr =>
  cases y with | mk vy =>
  rw [hl, hr] at he'
  rw [hl] at hly
  rw [hr] at hry
  cases vl with
  | inl dl =>
    cases vr with
    | inl dr =>
      have hdl : (⟨Sum.inl dr⟩ : CorrId) ≤ ⟨Sum.inl dl⟩ := he' ⟨Sum.inl dl⟩ le_rfl le_rfl
      have hEq : dl = dr := le_antisymm (by
        have h := leOfHom (SSet.yonedaEquiv e').hom; rw [hl, hr] at h; exact h) hdl
      subst hEq; exact hly
    | inr cr =>
      have hdl_le : (⟨Sum.inl dl⟩ : CorrId) ≤ ⟨Sum.inr dl⟩ := (le_rfl : dl ≤ dl)
      have hcr : (⟨Sum.inr cr⟩ : CorrId) ≤ ⟨Sum.inr dl⟩ := he' ⟨Sum.inr dl⟩ hdl_le le_rfl
      have hEq : dl = cr := le_antisymm (by
        have h := leOfHom (SSet.yonedaEquiv e').hom; rw [hl, hr] at h; exact h) hcr
      subst hEq
      cases vy with
      | inl _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hry)
      | inr cy => exact hly
  | inr cl =>
    cases vr with
    | inl _ =>
      have h := leOfHom (SSet.yonedaEquiv e').hom; rw [hl, hr] at h; exact False.elim h
    | inr cr =>
      have hcl : (⟨Sum.inr cr⟩ : CorrId) ≤ ⟨Sum.inr cl⟩ := he' ⟨Sum.inr cl⟩ le_rfl le_rfl
      have hEq : cl = cr := le_antisymm (by
        have h := leOfHom (SSet.yonedaEquiv e').hom; rw [hl, hr] at h; exact h) hcl
      subst hEq; exact hly

/-- **HTT Remark 7.3.1.3 (positive witness):** `PGood` induces an invertible comparison
`correspondenceComparison hfCorr hfGood` AND a left-adjointable square
`correspondenceNatIso hfCorr hfGood PGood_preserves_cartesian`. -/
theorem correspondence_good_isIso_and_leftAdjointable :
    IsIso (correspondenceComparison hfCorr hfGood) ∧
      IsLeftAdjointable (correspondenceNatIso hfCorr hfGood PGood_preserves_cartesian) :=
  ⟨(isIso_correspondenceComparison_iff_preserves_cartesian hfCorr hfGood).2
      PGood_preserves_cartesian,
    (isLeftAdjointable_correspondenceNatIso_iff_preserves_cocartesian hfCorr hfGood hcfCorr hcfGood
      PGood_preserves_cartesian).2 PGood_preserves_cocartesian⟩

/-- `PBad` STILL preserves all Cartesian edges (since `qROrd (pBadOrd c) = c` for every `c : Fin 2`). -/
theorem PBad_preserves_cartesian :
    ∀ e' : (Δ[1] : SSet.{0}) ⟶ nerve CorrId,
      IsCartesianEdge (PBad ≫ fCorr) e' → IsCartesianEdge fCorr (e' ≫ PBad) := by
  intro e' he'
  rw [PBad_comp_fCorr, GaloisCorr.isCartesianEdge_mapToInterval_iff] at he'
  dsimp only [fCorr]
  rw [GaloisCorr.isCartesianEdge_mapToInterval_iff]
  intro x hxr hxl
  have hLeft : (SSet.yonedaEquiv (e' ≫ PBad)).left = corrMapBad (SSet.yonedaEquiv e').left := rfl
  have hRight : (SSet.yonedaEquiv (e' ≫ PBad)).right = corrMapBad (SSet.yonedaEquiv e').right := rfl
  rw [hLeft] at hxl ⊢
  rw [hRight] at hxr
  cases hl : (SSet.yonedaEquiv e').left with | mk vl =>
  cases hr : (SSet.yonedaEquiv e').right with | mk vr =>
  cases x with | mk vx =>
  rw [hl, hr] at he'
  rw [hl] at hxl
  rw [hr] at hxr
  cases vl with
  | inl dl =>
    cases vr with
    | inl dr =>
      cases vx with
      | inl dx => exact he' ⟨Sum.inl dx⟩ hxr le_rfl
      | inr _ => exact False.elim hxr
    | inr cr =>
      cases vx with
      | inl dx =>
        have hqp : qROrd (pBadOrd cr) = cr := by fin_cases cr <;> rfl
        have hdx : dx ≤ cr := hqp ▸ (galois_qL_qR dx (pBadOrd cr)).1 hxr
        exact he' ⟨Sum.inl dx⟩ hdx le_rfl
      | inr _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hxl)
  | inr cl =>
    cases vr with
    | inl _ =>
      have hle := leOfHom (SSet.yonedaEquiv e').hom
      rw [hl, hr] at hle; exact False.elim hle
    | inr cr =>
      have hle : (⟨Sum.inr cr⟩ : CorrId) ≤ ⟨Sum.inr cl⟩ := he' ⟨Sum.inr cr⟩ le_rfl le_rfl
      have hcr : cl = cr := le_antisymm (by
        have h := leOfHom (SSet.yonedaEquiv e').hom; rw [hl, hr] at h; exact h) hle
      subst hcr
      exact hxr

/-- **HTT Remark 7.3.1.3 (negative control):** `PBad` preserves ALL Cartesian edges so
`correspondenceComparison hfCorr hfBad` IS a natural isomorphism, yet `PBad` fails to preserve
the coCartesian edge `inl 1 ⟶ inr 1` and therefore the induced square is NOT left adjointable. -/
theorem correspondence_bad_isIso_yet_not_leftAdjointable :
    IsIso (correspondenceComparison hfCorr hfBad) ∧
      ¬ IsLeftAdjointable (correspondenceNatIso hfCorr hfBad PBad_preserves_cartesian) := by
  refine ⟨(isIso_correspondenceComparison_iff_preserves_cartesian hfCorr hfBad).2
      PBad_preserves_cartesian, ?_⟩
  rw [isLeftAdjointable_correspondenceNatIso_iff_preserves_cocartesian hfCorr hfBad hcfCorr hcfBad
    PBad_preserves_cartesian]
  intro hPres
  have he1_le : (⟨Sum.inl 1⟩ : CorrId) ≤ ⟨Sum.inr 1⟩ := (le_rfl : (1 : Fin 2) ≤ 1)
  let e1 : (Δ[1] : SSet.{0}) ⟶ nerve CorrId :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE he1_le))
  have hE1 : SSet.yonedaEquiv e1 = ComposableArrows.mk₁ (homOfLE he1_le) :=
    SSet.yonedaEquiv.apply_symm_apply _
  have he1Cocart : IsCocartesianEdge (PBad ≫ fCorr) e1 := by
    rw [PBad_comp_fCorr, GaloisCorr.isCocartesianEdge_mapToInterval_iff]
    intro y hly hry
    have hL : (SSet.yonedaEquiv e1).left = ⟨Sum.inl 1⟩ := by rw [hE1]; rfl
    have hR : (SSet.yonedaEquiv e1).right = ⟨Sum.inr 1⟩ := by rw [hE1]; rfl
    rw [hL] at hly
    rw [hR] at hry ⊢
    cases y with | mk vy =>
    cases vy with
    | inl _ => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hry)
    | inr cy => exact hly
  have hImg := hPres e1 he1Cocart
  dsimp only [fCorr] at hImg
  rw [GaloisCorr.isCocartesianEdge_mapToInterval_iff] at hImg
  have hPBadL : (SSet.yonedaEquiv (e1 ≫ PBad)).left = ⟨Sum.inl (1 : Fin 2)⟩ := by
    change corrMapBad (SSet.yonedaEquiv e1).left = _
    rw [hE1]; rfl
  have hPBadR : (SSet.yonedaEquiv (e1 ≫ PBad)).right = ⟨Sum.inr (2 : Fin 3)⟩ := by
    change corrMapBad (SSet.yonedaEquiv e1).right = _
    rw [hE1]; rfl
  have hContra := hImg ⟨Sum.inr (1 : Fin 3)⟩
    (by rw [hPBadL]; exact (le_rfl : (1 : Fin 3) ≤ 1))
    (by rw [hPBadR]; exact le_rfl)
  rw [hPBadR] at hContra
  exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hContra

end

end LeftAdjointableSquaresExamples
