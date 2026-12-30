module

import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.NerveLeftFibrations
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples and Negative Controls for HTT Remark 7.3.1.5 (`FilteredDiagonalBaseChange`)

1. **Positive witnesses on the ∞-topos of spaces `spaces.{0}` and filtered `J = nerve (ULift.{1} ℕ)`**:
   - Constructs the composable geometric morphisms `δ : 𝒮 ⟶ Fun(J, 𝒮)`, `δ_* : Fun(J, 𝒮) ⟶ 𝒮`,
     and their composite `δ ≫ δ_* : 𝒮 ⟶ 𝒮` (`diagonalGeometricMorphism`,
     `limitGeometricMorphism`, `diagonalLimitComposite`).
   - For the non-identity geometric morphism `p := diagonalGeometricMorphism isInfinityTopos_spaces.{0} J hJ`:
     - proves the left base-change square is left adjointable
       (`IsLeftAdjointableSquare (leftSquareIso J p.pushforward)`),
     - proves the right base-change square is left adjointable
       (`IsLeftAdjointableSquare (rightSquareIso p J)`), and
     - proves `p.pushforward` is `ω`-continuous (`IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{0}`).
2. **Negative controls**:
   - Non-filteredness of the discrete two-point category `nerve (Discrete (ULift.{1} Bool))` and
     the empty simplicial set `⊥_ SSet.{0}`.
   - Necessity of colimit preservation for left adjointability of the left base-change square:
     `nerve Bool` admits `⊥_ SSet.{0}`-indexed colimits, and the functor
     `nerveMap constTrue : nerve Bool ⟶ nerve Bool` fails to preserve them, yielding
     `¬ IsLeftAdjointableSquare (leftSquareIso (⊥_ SSet.{0}) (nerveMap constTrue))` via
     `isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape`.
   - Necessity of filteredness for left exactness of `δ_!`: on `X = nerve Bool`, any left adjoint
     `L` of `diagonalFunctor (⊥_ SSet.{0}) (nerve Bool)` fails to be left exact (`¬ IsLeftExact L`).
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.FilteredDiagonalBaseChange
open scoped Simplicial

namespace FilteredDiagonalBaseChangeExamples

noncomputable section

/-! ### Part 1: Positive witnesses on `spaces.{0}` and `J = nerve (ULift.{1} ℕ)` -/

private abbrev NatIndex : SSet.{1} := nerve (ULift.{1} ℕ)

private theorem small_natIndex : FunctorToTypes.Small.{0} NatIndex :=
  small_nerve_uliftNat.{0, 1}

private theorem isFiltered_natIndex : IsFiltered NatIndex := by
  rw [isFiltered_nerve_iff_ordinary]
  exact
    { cocone_objs := fun ⟨m⟩ ⟨n⟩ ↦ ⟨⟨max m n⟩, homOfLE (le_max_left m n), homOfLE (le_max_right m n), trivial⟩
      cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨⟨0⟩⟩ }

/-- Positive witness: the diagonal geometric morphism `δ : 𝒮 ⟶ Fun(ℕ, 𝒮)` on the ∞-topos of spaces. -/
example : GeometricMorphism.{0, 1} spaces.{0} ((ihom NatIndex).obj spaces.{0}) :=
  haveI : FunctorToTypes.Small.{0} NatIndex := small_natIndex
  diagonalGeometricMorphism isInfinityTopos_spaces.{0} NatIndex isFiltered_natIndex

/-- Positive witness: the limit geometric morphism `δ_* : Fun(ℕ, 𝒮) ⟶ 𝒮` on the ∞-topos of spaces. -/
example : GeometricMorphism.{0, 1} ((ihom NatIndex).obj spaces.{0}) spaces.{0} :=
  haveI : FunctorToTypes.Small.{0} NatIndex := small_natIndex
  limitGeometricMorphism isInfinityTopos_spaces.{0} NatIndex

/-- Positive witness: the composable geometric morphism `𝒮 —δ→ Fun(ℕ, 𝒮) —δ_*→ 𝒮`. -/
example : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} :=
  haveI : FunctorToTypes.Small.{0} NatIndex := small_natIndex
  diagonalLimitComposite isInfinityTopos_spaces.{0} NatIndex isFiltered_natIndex

/-- Positive witness: for the non-identity geometric morphism `p = δ : 𝒮 ⟶ Fun(ℕ, 𝒮)`,
both the left and right squares of the base-change rectangle are left adjointable, and `p_*` is
`ω`-continuous. -/
example :
    haveI : FunctorToTypes.Small.{0} NatIndex := small_natIndex
    let p := diagonalGeometricMorphism isInfinityTopos_spaces.{0} NatIndex isFiltered_natIndex
    IsLeftAdjointableSquare (leftSquareIso NatIndex p.pushforward) ∧
      IsLeftAdjointableSquare (rightSquareIso p NatIndex) ∧
      IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{0} := by
  have : FunctorToTypes.Small.{0} NatIndex := small_natIndex
  let p := diagonalGeometricMorphism isInfinityTopos_spaces.{0} NatIndex isFiltered_natIndex
  let : spaces.{0}.Quasicategory := IsInfinityTopos.quasicategory isInfinityTopos_spaces.{0}
  refine ⟨?_, isLeftAdjointableSquare_rightSquare p NatIndex, ?_⟩
  · exact (isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape_geometricMorphism
      p NatIndex).2 fun c hc ↦
        isColimitDiagram_comp_diagonalFunctor (J := NatIndex) hc
  · exact (forall_isLeftAdjointableSquare_filtered_iff_isKappaContinuous p).1 fun J _ _ ↦
      (isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape_geometricMorphism p J).2
        fun c hc ↦ isColimitDiagram_comp_diagonalFunctor (J := NatIndex) hc

/-! ### Part 2: Negative controls -/

private theorem isEmpty_initial (d : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{0}).obj d) :=
  ⟨fun x ↦ ((initialIsInitial.to ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).app d x).property⟩

private theorem finite_initial : SSet.Finite (⊥_ SSet.{0}) := by
  let e : ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) ≅ ⊥_ SSet.{0} :=
    { hom :=
        { app := fun _ ↦ ↾fun x ↦ False.elim x.property
          naturality := fun _ _ _ ↦ by ext x; exact False.elim x.property }
      inv := initial.to _
      hom_inv_id := by ext _ x; exact False.elim x.property
      inv_hom_id := initial.hom_ext _ _ }
  have : SSet.Finite ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) :=
    SSet.finite_of_hasDimensionLT _ 0 fun _ h ↦ absurd h (Nat.not_lt_zero _)
  exact SSet.finite_of_iso e

/-- Negative control 1: the discrete two-point ∞-category `nerve (Discrete (ULift.{1} Bool))` is
not filtered. -/
example : ¬ IsFiltered (nerve (Discrete (ULift.{1} Bool))) := by
  rw [isFiltered_nerve_iff_ordinary]
  intro hF
  obtain ⟨k, f, g, _⟩ :=
    hF.cocone_objs (Discrete.mk (ULift.up false)) (Discrete.mk (ULift.up true))
  have hf : false = k.as.down := congrArg ULift.down (Discrete.eq_of_hom f)
  have hg : true = k.as.down := congrArg ULift.down (Discrete.eq_of_hom g)
  exact Bool.false_ne_true (hf.trans hg.symm)

/-- Negative control 2: the empty simplicial set `⊥_ SSet.{0}` is not filtered. -/
example : ¬ IsFiltered (⊥_ SSet.{0}) := by
  rw [isFiltered_iff]
  rintro ⟨_, hExt⟩
  obtain ⟨g, _⟩ := hExt (K := ⊥_ SSet.{0}) finite_initial (𝟙 (⊥_ SSet.{0}))
  exact (isEmpty_initial (op ⦋0⦌)).false
    (g.app (op ⦋0⦌) (simplicialRightConeVertex (⊥_ SSet.{0})))

private def constTrue : Bool ⥤ Bool := (Functor.const Bool).obj true

private def boolVert (b : Bool) : (nerve Bool) _⦋0⦌ := nerveEquiv.symm b

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_nerve_bool_iff (b : Bool) :
    LeanFormalizations.Quasicategories.IsInitial (nerve Bool) (boolVert b) ↔ b = false := by
  unfold boolVert
  rw [← SimplicialMap.isHInitial_iff_isInitial, SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial]
  constructor
  · rintro ⟨h⟩
    have hle : b ≤ false := leOfHom (h.to false)
    cases b
    · rfl
    · exact absurd hle (by decide)
  · rintro rfl
    exact ⟨IsInitial.ofUniqueHom (fun x ↦ homOfLE (Bool.false_le x))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem admitsEmptyColimits_nerveBool :
    ∀ d : (⊥_ SSet.{0}) ⟶ nerve Bool,
      ∃ c : simplicialRightCone (⊥_ SSet.{0}) ⟶ nerve Bool,
        simplicialRightConeDiagram.app (⊥_ SSet.{0}) ≫ c = d ∧ IsColimitDiagram c := by
  intro d
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{0})) (Δ[0] : SSet.{0})
  refine ⟨e.inv ≫ SSet.const (boolVert false), initial.hom_ext _ _, ?_⟩
  exact (isInitial_iff_isColimitDiagram_empty (X := nerve Bool) (boolVert false)).1
    ((isInitial_nerve_bool_iff false).2 rfl)

/-- Negative control 3: `nerveMap constTrue : nerve Bool ⟶ nerve Bool` fails to preserve
`⊥_ SSet.{0}`-indexed colimits (it sends the initial object `false` to `true`), so by
`isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape` the left base-change square
`leftSquareIso (⊥_ SSet.{0}) (nerveMap constTrue)` is **not** left adjointable. -/
example : ¬ IsLeftAdjointableSquare (leftSquareIso (⊥_ SSet.{0}) (nerveMap constTrue)) := by
  rw [isLeftAdjointableSquare_leftSquare_iff_preservesColimitsOfShape
    admitsEmptyColimits_nerveBool admitsEmptyColimits_nerveBool]
  intro hPres
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{0})) (Δ[0] : SSet.{0})
  have hc : IsColimitDiagram (e.inv ≫ SSet.const (boolVert false)) :=
    (isInitial_iff_isColimitDiagram_empty (X := nerve Bool) (boolVert false)).1
      ((isInitial_nerve_bool_iff false).2 rfl)
  have hcp := hPres _ hc
  rw [Category.assoc, SSet.const_comp] at hcp
  have hMap : (nerveMap constTrue).app (op ⦋0⦌) (boolVert false) = boolVert true :=
    ComposableArrows.ext₀ rfl
  rw [hMap] at hcp
  have hInit : LeanFormalizations.Quasicategories.IsInitial (nerve Bool) (boolVert true) :=
    (isInitial_iff_isColimitDiagram_empty (X := nerve Bool) (boolVert true)).2 hcp
  exact Bool.false_ne_true ((isInitial_nerve_bool_iff true).1 hInit).symm

private theorem counit_obj_boolVert (b : Bool) :
    (nerveAdjunction.counit.app (Cat.of Bool)).toFunctor.obj
      (HomotopyCategory.mk (boolVert b)) = b := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveAdjunction.right_triangle_components (Cat.of Bool)) (op ⦋0⦌))
    (boolVert b))
  change (nerveAdjunction.counit.app (Cat.of Bool)).toFunctor.obj
    (nerveEquiv ((nerveAdjunction.unit.app (nerve Bool)).app (op ⦋0⦌) (boolVert b))) = b at h
  exact (congrArg (nerveAdjunction.counit.app (Cat.of Bool)).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve Bool) (boolVert b))).symm.trans h

/-- Negative control 4: necessity of filteredness of `J` for left exactness of the colimit functor
`δ_!`. For `J = ⊥_ SSet.{0}` (not filtered) and `X = nerve Bool`, any left adjoint `L` of
`diagonalFunctor (⊥_ SSet.{0}) (nerve Bool)` sends the terminal object of `Fun(⊥, nerve Bool)` to
the initial object `false`, hence is **not** left exact. -/
example (L : ((ihom (⊥_ SSet.{0})).obj (nerve Bool)) ⟶ nerve Bool)
    (hAdj : IsQuasicategoryLeftAdjoint L (diagonalFunctor (⊥_ SSet.{0}) (nerve Bool))) :
    ¬ IsLeftExact L := by
  let J := ⊥_ SSet.{0}
  let X := nerve Bool
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  intro hLE
  obtain ⟨adj⟩ := IsQuasicategoryLeftAdjoint.nonempty_adjunction hAdj
  have hHomIso : ∀ a b : ((ihom J).obj X) _⦋0⦌,
      Nonempty (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) := by
    intro a b
    have hIso : ((ihom J).obj X) ≅ (Δ[0] : SSet.{0}) :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := (ihom.adjunction J).homEquiv (Δ[0] : SSet.{0}) X
          { app := fun d ↦ ↾fun x ↦ (isEmpty_initial d).elim x.1
            naturality := fun d _ _ ↦ by ext x; exact (isEmpty_initial d).elim x.1 }
        hom_inv_id := by
          apply ((ihom.adjunction J).homEquiv ((ihom J).obj X) X).symm.injective
          ext d x
          exact (isEmpty_initial d).elim x.1
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hEq : a = b := by
      have ha : hIso.hom.app (op ⦋0⦌) a = hIso.hom.app (op ⦋0⦌) b := by
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      have := congrArg (hIso.inv.app (op ⦋0⦌)) ha
      simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hIso.hom_inv_id,
        NatTrans.id_app, ConcreteCategory.id_apply] using this
    subst hEq
    exact ⟨𝟙 _⟩
  -- Since `L ⊣ δ`, `Hom(L(x), false) ≃ Hom(x, δ(false))` is nonempty for every vertex `x`,
  -- so `L(x) ≤ false`, hence `L(x) = false` for all vertices `x`.
  have hLFalse : ∀ x : ((ihom J).obj X) _⦋0⦌, L.app (op ⦋0⦌) x = boolVert false := by
    intro x
    have hToFalse : (mapHomotopyCategory L).obj (HomotopyCategory.mk x) ⟶
        HomotopyCategory.mk (boolVert false) :=
      (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk (boolVert false))).symm
        (hHomIso x ((diagonalFunctor J X).app (op ⦋0⦌) (boolVert false))).some
    let b : Bool := nerveEquiv (L.app (op ⦋0⦌) x)
    have hVertEq : L.app (op ⦋0⦌) x = boolVert b := ComposableArrows.ext₀ rfl
    have hToFalse' : HomotopyCategory.mk (boolVert b) ⟶ HomotopyCategory.mk (boolVert false) := by
      rw [← hVertEq]
      exact hToFalse
    have hle : b ≤ false := by
      have m : b ⟶ false :=
        eqToHom (counit_obj_boolVert b).symm ≫
          (nerveAdjunction.counit.app (Cat.of Bool)).toFunctor.map hToFalse' ≫
          eqToHom (counit_obj_boolVert false)
      exact leOfHom m
    have hb : b = false := by
      cases hb' : b
      · rfl
      · rw [hb'] at hle
        exact absurd hle (by decide)
    rw [hVertEq, hb]
  -- Take the left fibration `p = nerveMap (const true) : nerve PUnit ⟶ nerve Bool`.
  -- `nerve PUnit` is cofiltered, whereas `pullback L p` is empty (since `L` lands in `false ≠ true`).
  let incTrue : PUnit.{1} ⥤ Bool := (Functor.const PUnit.{1}).obj true
  have hLeftFib : IsLeftFibration (nerveMap incTrue) := by
    rw [← cofiberedInGroupoids_iff_isLeftFibration_nerveMap]
    refine ⟨fun x y f ↦ ?_, fun {x y} f z ↦ ?_⟩
    · have hy : y = true := by
        have hle : true ≤ y := leOfHom f
        cases y
        · exact absurd hle (by decide)
        · rfl
      subst hy
      exact ⟨PUnit.unit, 𝟙 PUnit.unit, rfl, Subsingleton.elim _ _⟩
    · refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨𝟙 _, ?_⟩⟩
      cases b with
      | mk pair hp =>
        apply Subtype.ext
        exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hCofiltered : IsKappaCofiltered (nerve PUnit.{1}) Cardinal.aleph0.{0} := by
    have hSub : ∀ d, Subsingleton ((nerve PUnit.{1}).obj d) := fun _ ↦
      ⟨fun _ _ ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)⟩
    have hSubOp : ∀ d, Subsingleton ((nerve PUnit.{1}).op.obj d) := fun d ↦
      ⟨fun _ _ ↦ SSet.opObjEquiv.injective ((hSub d).elim _ _)⟩
    have hIsoOp : (nerve PUnit.{1}).op ≅ nerve PUnit.{1} :=
      { hom :=
          { app := fun _ ↦ ↾fun _ ↦ { obj := fun _ ↦ PUnit.unit, map := fun _ ↦ 𝟙 _ }
            naturality := fun _ d _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hSub d).elim _ _ }
        inv :=
          { app := fun _ ↦ ↾fun _ ↦ { obj := fun _ ↦ PUnit.unit, map := fun _ ↦ 𝟙 _ }
            naturality := fun _ d _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hSubOp d).elim _ _ }
        hom_inv_id :=
          NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hSubOp d).elim _ _)
        inv_hom_id :=
          NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hSub d).elim _ _) }
    refine (isKappaFiltered_iff_of_iso hIsoOp Cardinal.aleph0.{0}).2 ?_
    change IsFiltered (nerve PUnit.{1})
    rw [isFiltered_nerve_iff_ordinary]
    exact
      { cocone_objs := fun _ _ ↦ ⟨PUnit.unit, 𝟙 _, 𝟙 _, trivial⟩
        cocone_maps := fun _ _ _ _ ↦ ⟨PUnit.unit, 𝟙 _, Subsingleton.elim _ _⟩
        nonempty := ⟨PUnit.unit⟩ }
  have hPbCofiltered : IsKappaCofiltered (pullback L (nerveMap incTrue)) Cardinal.aleph0.{0} :=
    hLE.2.2.2 (nerveMap incTrue) hLeftFib hCofiltered
  have hPbFiltered : IsFiltered (pullback L (nerveMap incTrue)).op := hPbCofiltered
  rw [isFiltered_iff] at hPbFiltered
  obtain ⟨g, _⟩ := hPbFiltered.2 (K := ⊥_ SSet.{0}) finite_initial (initial.to _)
  let zOp : (pullback L (nerveMap incTrue)).op _⦋0⦌ :=
    g.app (op ⦋0⦌) (simplicialRightConeVertex (⊥_ SSet.{0}))
  let z : (pullback L (nerveMap incTrue)) _⦋0⦌ := SSet.opObjEquiv zOp
  have hEq := ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := L) (g := nerveMap incTrue)) (op ⦋0⦌)) z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hEq
  have hLval : L.app (op ⦋0⦌) ((pullback.fst L (nerveMap incTrue)).app (op ⦋0⦌) z) =
      boolVert false :=
    hLFalse _
  have hRval : (nerveMap incTrue).app (op ⦋0⦌)
      ((pullback.snd L (nerveMap incTrue)).app (op ⦋0⦌) z) = boolVert true :=
    ComposableArrows.ext₀ rfl
  have hVert : boolVert false = boolVert true :=
    hLval.symm.trans (hEq.trans hRval)
  exact Bool.false_ne_true (nerveEquiv.symm.injective hVert)

end

end FilteredDiagonalBaseChangeExamples
