module

import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Examples and Negative Controls for Proper Geometric Morphisms (HTT Definition 7.3.1.4)

1. **Positive witnesses**:
   - The identity geometric morphism on `𝒮 = spaces.{0}` is proper (`isProperGeometricMorphism_id`).
   - Non-vacuous Cartesian rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{0}` over `𝟙 𝒮`: we prove
     `IsCartesianRectangle R`, `IsPullbackSquare (outerSquareInclusion ≫ R)` via
     `isCartesianRectangle_iff_right_and_outer`, and `IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R)`
     by applying `IsProperGeometricMorphism`.
   - Equivalence, pullback-stability, and homotopy-invariance witnesses on `𝒮` via
     `exists_toposSquare_of_areHomotopic`, `isPullbackSquare_of_isEquivalence_horizontal`,
     `isProperGeometricMorphism_of_isPullbackSquare`, and
     `isProperGeometricMorphism_iff_of_areHomotopic`.
2. **Negative control**:
   - Let `pairTopos := ∏ᶜ (fun _ : ULift.{1} Bool ↦ spaces.{0})` and let
     `p₀ : GeometricMorphism.{0, 1} spaces.{0} pairTopos` be the product geometric morphism
     (`productGeometricMorphism`) whose inverse image is the `false`-projection and whose
     pushforward sends `X ↦ (X, 1_𝒮)`.
   - The commuting square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{0}` with top `p₀`, left `p₀`, right `𝟙 pairTopos`,
     and bottom `𝟙 pairTopos` (constructed by `exists_toposSquare_of_areHomotopic`) fails to be
     left adjointable (`¬ IsLeftAdjointableToposSquare σ`): evaluating the Beck–Chevalley mate at
     `(1_𝒮, ∅) ∈ pairTopos` would induce a morphism `1_𝒮 ⟶ ∅` in `ho(𝒮)`, contradicting
     `nonempty_edge_onePointSpace_iff`.
   - Consequently, `σ` also fails to be a pullback square in `rTop.{0}` (`¬ IsPullbackSquare σ`):
     pasting `σ` on the left with the degenerate horizontal-identity square over `𝟙 pairTopos`
     would otherwise yield a Cartesian rectangle over `𝟙 pairTopos`, contradicting
     `isProperGeometricMorphism_id`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
  HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace ProperGeometricMorphismsExamples

noncomputable section

private abbrev idSpaces : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} :=
  identityGeometricMorphism isInfinityTopos_spaces.{0}

/-- Helper: any horizontal-constant square `snd Δ[1] Δ[1] ≫ e` in `rTop.{0}` has categorical
equivalence horizontal edges and is therefore a pullback square in `rTop.{0}`. -/
private theorem isPullbackSquare_snd_comp (e : (Δ[1] : SSet.{2}) ⟶ rTop.{0}) :
    IsPullbackSquare (snd (Δ[1] : SSet.{2}) Δ[1] ≫ e) := by
  have hdeg_eq : ∀ (j : Fin 2) (hside : (Δ[1] : SSet.{2}) ⟶ rTop.{0}),
      hside = SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) →
      SSet.categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (hside ≫ rTop.ι))) := by
    intro j hside hhside
    let v : (rTop.{0} : SSet.{2}) _⦋0⦌ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)
    have hedge : SSet.yonedaEquiv hside = (rTop.{0} : SSet.{2}).σ 0 v := by
      rw [hhside]
      change (rTop.{0} : SSet.{2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v =
        (rTop.{0} : SSet.{2}).map (SimplexCategory.σ (0 : Fin 1)).op v
      have hc : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext k
        exact (Nat.lt_one_iff.mp ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom k).isLt).trans
          (Nat.lt_one_iff.mp ((SimplexCategory.σ (0 : Fin 1)).toOrderHom k).isLt).symm
      rw [hc]
    have hsub : SSet.yonedaEquiv (hside ≫ rTop.ι) = (SSet.yonedaEquiv hside).1 := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [hsub, hedge]
    exact (isIso_homMk_rTop_iff ((rTop.{0} : SSet.{2}).σ 0 v)).1 (by
      have hiso : IsIso (homMk (Edge.id v)) := by
        rw [SSet.HomotopyCategory.homMk_id]
        infer_instance
      obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.id v)).1 hiso
      exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq rfl⟩)
  refine isPullbackSquare_of_isEquivalence_horizontal (snd (Δ[1] : SSet.{2}) Δ[1] ≫ e) ?_ ?_
  · have htop : squareTopEdge (snd (Δ[1] : SSet.{2}) Δ[1] ≫ e) =
        SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp only [squareTopEdge]
      rw [← Category.assoc]
      have h0 : SSet.ι₀ ≫ snd (Δ[1] : SSet.{2}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [h0, SSet.const_comp]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ (hdeg_eq 0 _ htop)
        (SSet.categoricalEquivalences.of_isIso _))
  · have hbot : squareBottomEdge (snd (Δ[1] : SSet.{2}) Δ[1] ≫ e) =
        SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      dsimp only [squareBottomEdge]
      rw [← Category.assoc]
      have h1 : SSet.ι₁ ≫ snd (Δ[1] : SSet.{2}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [h1, SSet.const_comp]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ (hdeg_eq 1 _ hbot)
        (SSet.categoricalEquivalences.of_isIso _))

/-! ### Part 1: Positive Witnesses -/

/-- Positive witness 1: the identity geometric morphism on `𝒮 = spaces.{0}` is proper. -/
example : IsProperGeometricMorphism idSpaces :=
  isProperGeometricMorphism_id isInfinityTopos_spaces.{0}

/-- Positive witness 2: an explicit inhabited Cartesian rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{0}` over
`𝟙 𝒮` whose outer square is a pullback and whose left square is left adjointable. -/
example : ∃ R : (Δ[2] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
    IsCartesianRectangle R ∧
    IsPullbackSquare (outerSquareInclusion ≫ R) ∧
    rectangleRightEdge R = geometricMorphismEdge idSpaces ∧
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  let e := geometricMorphismEdge idSpaces
  let R : (Δ[2] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0} := snd (Δ[2] : SSet.{2}) Δ[1] ≫ e
  have hL_eq : leftSquareInclusion ≫ R = snd (Δ[1] : SSet.{2}) Δ[1] ≫ e := by
    dsimp only [leftSquareInclusion, R]
    rw [← Category.assoc]
    have h : (stdSimplex.δ (2 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{2})) ≫ snd Δ[2] Δ[1] = snd Δ[1] Δ[1] := by
      simp
    rw [h]
  have hR_eq : rightSquareInclusion ≫ R = snd (Δ[1] : SSet.{2}) Δ[1] ≫ e := by
    dsimp only [rightSquareInclusion, R]
    rw [← Category.assoc]
    have h : (stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{2})) ≫ snd Δ[2] Δ[1] = snd Δ[1] Δ[1] := by
      simp
    rw [h]
  have hCart : IsCartesianRectangle R := by
    refine ⟨?_, ?_⟩
    · rw [hL_eq]; exact isPullbackSquare_snd_comp e
    · rw [hR_eq]; exact isPullbackSquare_snd_comp e
  have hOuter : IsPullbackSquare (outerSquareInclusion ≫ R) :=
    ((isCartesianRectangle_iff_right_and_outer R).1 hCart).2
  have hEdge : rectangleRightEdge R = e := by
    rw [rectangleRightEdge, hR_eq, squareRightEdge, ← Category.assoc]
    have h : leftCylinderEndpoint 1 (Δ[1] : SSet.{2}) ≫ snd Δ[1] Δ[1] = 𝟙 Δ[1] := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [h, Category.id_comp]
  exact ⟨R, hCart, hOuter, hEdge, isProperGeometricMorphism_id isInfinityTopos_spaces.{0} R hCart hEdge⟩

/-- Positive witness 3: constructing a pullback square in `rTop.{0}` via
`exists_toposSquare_of_areHomotopic` and transferring properness along pullback and homotopy. -/
example : ∃ σ : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
    IsPullbackSquare σ ∧ IsLeftAdjointableToposSquare σ ∧
    IsProperGeometricMorphism idSpaces := by
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ := exists_toposSquare_of_areHomotopic
    idSpaces idSpaces idSpaces idSpaces (AreHomotopic.refl _)
  have hEqOfId : ∀ (ed : (Δ[1] : SSet.{2}) ⟶ rTop.{0}),
      ed = geometricMorphismEdge idSpaces →
      SSet.categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (ed ≫ rTop.ι))) := by
    intro ed hed
    rw [hed]
    obtain ⟨h₁, h₀, heq⟩ := edgeFunctor_geometricMorphismEdge idSpaces
    rw [heq]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val h₁)))
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.id_mem _)
        (SSet.categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val h₀).symm)))
  have hTopEq : SSet.categoricalEquivalences (squareTop σ) :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ (hEqOfId _ hTop)
        (SSet.categoricalEquivalences.of_isIso _))
  have hBotEq : SSet.categoricalEquivalences (squareBottom σ) :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ (hEqOfId _ hBot)
        (SSet.categoricalEquivalences.of_isIso _))
  have hPB : IsPullbackSquare σ := isPullbackSquare_of_isEquivalence_horizontal σ hTopEq hBotEq
  have hLA : IsLeftAdjointableToposSquare σ :=
    isLeftAdjointableToposSquare_of_isEquivalence_horizontal σ hTopEq hBotEq
  have hProp : IsProperGeometricMorphism idSpaces :=
    (isProperGeometricMorphism_iff_of_areHomotopic (AreHomotopic.refl _)).1
      (isProperGeometricMorphism_of_isPullbackSquare σ hPB hLeft hRight
        (isProperGeometricMorphism_id isInfinityTopos_spaces.{0}))
  exact ⟨σ, hPB, hLA, hProp⟩

/-! ### Part 2: Negative Control — Non-Adjointable and Non-Pullback Square in `rTop.{0}` -/

private abbrev pairIdx : Type 1 := ULift.{1} Bool

private abbrev pairSpaces : pairIdx → SSet.{1} := fun _ ↦ spaces.{0}

private abbrev pairTopos : SSet.{1} := ∏ᶜ pairSpaces

private theorem isInfinityTopos_pairTopos : IsInfinityTopos.{0, 1} pairTopos :=
  isInfinityTopos_pi (fun _ ↦ isInfinityTopos_spaces.{0})

private def prodGMFalse : GeometricMorphism.{0, 1} spaces.{0} pairTopos :=
  productGeometricMorphism (fun _ ↦ isInfinityTopos_spaces.{0})
    (t := fun _ ↦ spaces.ofKan onePointSpace.{0})
    (fun _ ↦ isFinal_onePointSpace.{0}) (ULift.up false)

private def idPairTopos : GeometricMorphism.{0, 1} pairTopos pairTopos :=
  identityGeometricMorphism isInfinityTopos_pairTopos

/-- Negative control: there exists a commuting square `σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{0}` whose top and
left edges are `prodGMFalse : 𝒮 ⟶ 𝒮 × 𝒮` and whose right and bottom edges are `𝟙 (𝒮 × 𝒮)` which
is **neither** left adjointable **nor** a pullback square in `rTop.{0}`. -/
example : ∃ σ : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
    squareTopEdge σ = geometricMorphismEdge prodGMFalse ∧
    squareLeftEdge σ = geometricMorphismEdge prodGMFalse ∧
    squareRightEdge σ = geometricMorphismEdge idPairTopos ∧
    squareBottomEdge σ = geometricMorphismEdge idPairTopos ∧
    ¬ IsLeftAdjointableToposSquare σ ∧
    ¬ IsPullbackSquare σ := by
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ := exists_toposSquare_of_areHomotopic
    prodGMFalse prodGMFalse idPairTopos idPairTopos
    (by simp [idPairTopos, identityGeometricMorphism]; exact AreHomotopic.refl _)
  have hNotLA : ¬ IsLeftAdjointableToposSquare σ := by
    intro hLA
    have hCorner : ∀ {X Y : SSet.{1}} (e : (Δ[1] : SSet.{2}) ⟶ rTop.{0})
        (p : GeometricMorphism.{0, 1} X Y)
        {A B : SmallQuasicategory.{1}}
        (hsrc : catInfinity.vertexEquiv.{1} ((largeCatInfinity.{0}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.ι))) = A)
        (htgt : catInfinity.vertexEquiv.{1} ((largeCatInfinity.{0}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.ι))) = B),
        e = geometricMorphismEdge p →
        ∃ (hA : A.1 = X) (hB : B.1 = Y),
          eqToHom (congrArg Subtype.val hsrc).symm ≫
            edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫
            eqToHom (congrArg Subtype.val htgt) =
          eqToHom hA ≫ p.pushforward ≫ eqToHom hB.symm := by
      rintro X Y e p A B hsrc htgt rfl
      obtain ⟨h₁, h₀, heq⟩ := edgeFunctor_geometricMorphismEdge p
      let h1' : vertexCarrier ((largeCatInfinity.{0}).δ 1
          (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))) = X := congrArg Subtype.val h₁
      let h0' : vertexCarrier ((largeCatInfinity.{0}).δ 0
          (SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))) = Y := congrArg Subtype.val h₀
      change edgeFunctor _ = eqToHom h1' ≫ p.pushforward ≫ eqToHom h0'.symm at heq
      refine ⟨(congrArg Subtype.val hsrc).symm.trans h1',
        (congrArg Subtype.val htgt).symm.trans h0', ?_⟩
      rw [heq]
      simp [Category.assoc]
    obtain ⟨h00, h10, hTopEq⟩ := hCorner _ prodGMFalse (squareTopEdge_src σ) (squareTopEdge_tgt σ) hTop
    obtain ⟨h01, h11, hBotEq⟩ := hCorner _ idPairTopos (squareBottomEdge_src σ) (squareBottomEdge_tgt σ) hBot
    obtain ⟨h00', h01', hLeftEq⟩ := hCorner _ prodGMFalse (squareLeftEdge_src σ) (squareLeftEdge_tgt σ) hLeft
    obtain ⟨h10', h11', hRightEq⟩ := hCorner _ idPairTopos (squareRightEdge_src σ) (squareRightEdge_tgt σ) hRight
    have hTop_fun : squareTop σ = eqToHom h00 ≫ prodGMFalse.pushforward ≫ eqToHom h10.symm := hTopEq
    have hBot_fun : squareBottom σ = eqToHom h01 ≫ 𝟙 pairTopos ≫ eqToHom h11.symm := hBotEq
    have hLeft_fun : squareLeft σ = eqToHom h00 ≫ prodGMFalse.pushforward ≫ eqToHom h01.symm := hLeftEq
    have hRight_fun : squareRight σ = eqToHom h10 ≫ 𝟙 pairTopos ≫ eqToHom h11.symm := hRightEq
    -- Build explicit homotopy-category left adjoints for `squareTop σ` and `squareBottom σ`.
    have : pairTopos.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_pairTopos
    have hAdjTop : IsQuasicategoryLeftAdjoint
        (eqToHom h10 ≫ prodGMFalse.inverseImage ≫ eqToHom h00.symm) (squareTop σ) := by
      rw [hTop_fun]
      have h1 := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (f := eqToHom h10) (g := eqToHom h10.symm)
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have h2 := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (f := eqToHom h00.symm) (g := eqToHom h00)
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _
        (isQuasicategoryLeftAdjoint_comp _ _ _ _ h1 prodGMFalse.adjunction) h2
      simpa [Category.assoc] using hcomp
    have hAdjBot : IsQuasicategoryLeftAdjoint
        (eqToHom h11 ≫ 𝟙 pairTopos ≫ eqToHom h01.symm) (squareBottom σ) := by
      rw [hBot_fun]
      have h1 := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (f := eqToHom h11) (g := eqToHom h11.symm)
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have h2 := isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (f := eqToHom h01.symm) (g := eqToHom h01)
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _
        (isQuasicategoryLeftAdjoint_comp _ _ _ _ h1
          (isQuasicategoryLeftAdjoint_id_of_isInfinityTopos isInfinityTopos_pairTopos)) h2
      simpa [Category.assoc] using hcomp
    obtain ⟨adjTop⟩ := hAdjTop.nonempty_adjunction
    obtain ⟨adjBot⟩ := hAdjBot.nonempty_adjunction
    have hIsoNat : IsIso (pushPullTransform adjBot adjTop (toposSquareIso σ).hom) :=
      (isLeftAdjointable_iff_isIso_pushPullTransform adjBot adjTop (toposSquareIso σ)).1 hLA
    -- Evaluate the push-pull isomorphism at `(1_𝒮, ∅) ∈ pairTopos`.
    let xPairMap : (Δ[0] : SSet.{1}) ⟶ pairTopos :=
      Pi.lift fun b : pairIdx ↦
        (SSet.const (if b.down then spaces.ofKan presheaves.emptySpace.{0}
          else spaces.ofKan onePointSpace.{0}) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
    let xPair : pairTopos _⦋0⦌ := xPairMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let x10 : (squareCorner σ 1 0) _⦋0⦌ := (eqToHom h10.symm).app (op ⦋0⦌) xPair
    have hAppIso : IsIso ((pushPullTransform adjBot adjTop (toposSquareIso σ).hom).app
        (HomotopyCategory.mk x10)) :=
      NatIso.isIso_app_of_isIso _ _
    let γInv := @inv _ _ _ _ _ hAppIso
    -- Push `γInv` from `squareCorner σ 0 1` to `pairTopos`, then project to the `true` factor `𝒮`.
    let Fproj : (squareCorner σ 0 1).HomotopyCategory ⥤ spaces.{0}.HomotopyCategory :=
      mapHomotopyCategory (eqToHom h01 ≫ Pi.π pairSpaces (ULift.up true))
    let m : Fproj.obj ((mapHomotopyCategory (eqToHom h10 ≫ prodGMFalse.inverseImage ≫ eqToHom h00.symm) ⋙
          mapHomotopyCategory (squareLeft σ)).obj (HomotopyCategory.mk x10)) ⟶
        Fproj.obj ((mapHomotopyCategory (squareRight σ) ⋙
          mapHomotopyCategory (eqToHom h11 ≫ 𝟙 pairTopos ≫ eqToHom h01.symm)).obj
          (HomotopyCategory.mk x10)) :=
      Fproj.map γInv
    have hSrcObj : Fproj.obj ((mapHomotopyCategory (eqToHom h10 ≫ prodGMFalse.inverseImage ≫ eqToHom h00.symm) ⋙
          mapHomotopyCategory (squareLeft σ)).obj (HomotopyCategory.mk x10)) =
        HomotopyCategory.mk (spaces.ofKan onePointSpace.{0}) := by
      change HomotopyCategory.mk (((eqToHom h10.symm) ≫
        (eqToHom h10 ≫ prodGMFalse.inverseImage ≫ eqToHom h00.symm) ≫
        squareLeft σ ≫ eqToHom h01 ≫ Pi.π pairSpaces (ULift.up true)).app (op ⦋0⦌) xPair) = _
      rw [hLeft_fun]
      have hcomp : eqToHom h10.symm ≫ (eqToHom h10 ≫ prodGMFalse.inverseImage ≫ eqToHom h00.symm) ≫
          (eqToHom h00 ≫ prodGMFalse.pushforward ≫ eqToHom h01.symm) ≫ eqToHom h01 ≫
          Pi.π pairSpaces (ULift.up true) =
          SSet.const (spaces.ofKan onePointSpace.{0}) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [prodGMFalse, productGeometricMorphism_pushforward,
          factorInclusion_π_of_ne (t := fun _ ↦ spaces.ofKan onePointSpace.{0}) (by decide),
          SSet.comp_const]
      rw [hcomp]
      rfl
    have hTgtObj : Fproj.obj ((mapHomotopyCategory (squareRight σ) ⋙
          mapHomotopyCategory (eqToHom h11 ≫ 𝟙 pairTopos ≫ eqToHom h01.symm)).obj
          (HomotopyCategory.mk x10)) =
        HomotopyCategory.mk (spaces.ofKan presheaves.emptySpace.{0}) := by
      change HomotopyCategory.mk (((eqToHom h10.symm) ≫
        squareRight σ ≫ (eqToHom h11 ≫ 𝟙 pairTopos ≫ eqToHom h01.symm) ≫
        eqToHom h01 ≫ Pi.π pairSpaces (ULift.up true)).app (op ⦋0⦌) xPair) = _
      rw [hRight_fun]
      have hcomp : eqToHom h10.symm ≫ (eqToHom h10 ≫ 𝟙 pairTopos ≫ eqToHom h11.symm) ≫
          (eqToHom h11 ≫ 𝟙 pairTopos ≫ eqToHom h01.symm) ≫ eqToHom h01 ≫
          Pi.π pairSpaces (ULift.up true) = Pi.π pairSpaces (ULift.up true) := by
        simp
      rw [hcomp]
      dsimp only [xPair, xPairMap]
      have hπ : (Pi.lift (f := pairSpaces) fun b : pairIdx ↦
            (SSet.const (if b.down then spaces.ofKan presheaves.emptySpace.{0}
              else spaces.ofKan onePointSpace.{0}) : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) ≫
          Pi.π pairSpaces (ULift.up true) =
          SSet.const (spaces.ofKan presheaves.emptySpace.{0}) := by
        simp
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hπ]
      rfl
    let m' : HomotopyCategory.mk (spaces.ofKan onePointSpace.{0}) ⟶
        HomotopyCategory.mk (spaces.ofKan presheaves.emptySpace.{0}) :=
      eqToHom hSrcObj.symm ≫ m ≫ eqToHom hTgtObj
    obtain ⟨e, -⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
      ((toEdgeHomotopyCategory spaces.{0}).map m')
    obtain ⟨v⟩ := (nonempty_edge_onePointSpace_iff (spaces.ofKan presheaves.emptySpace.{0})).1
      ⟨Edge.ofTruncated e⟩
    rw [spaces.vertexEquiv_ofKan] at v
    exact v.elim
  have hNotPB : ¬ IsPullbackSquare σ := by
    intro hPB
    let R : (Δ[2] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0} :=
      (stdSimplex.σ (1 : Fin 2) ▷ (Δ[1] : SSet.{2})) ≫ σ
    have hL : leftSquareInclusion ≫ R = σ := by
      dsimp only [leftSquareInclusion, R]
      rw [← Category.assoc]
      have h : (stdSimplex.δ (2 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{2})) ≫
          (stdSimplex.σ (1 : Fin 2) ▷ Δ[1]) = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          apply stdSimplex.ext; intro k
          change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
            ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (x.down.toOrderHom k)) = x.down.toOrderHom k
          generalize ht : x.down.toOrderHom k = t
          fin_cases t <;> rfl
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          rfl
      rw [h, Category.id_comp]
    have hR : rightSquareInclusion ≫ R = snd (Δ[1] : SSet.{2}) Δ[1] ≫ squareRightEdge σ := by
      dsimp only [rightSquareInclusion, R, squareRightEdge]
      rw [← Category.assoc, ← Category.assoc]
      have h : (stdSimplex.δ (0 : Fin 3) ⊗ₘ 𝟙 (Δ[1] : SSet.{2})) ≫
          (stdSimplex.σ (1 : Fin 2) ▷ Δ[1]) =
          snd (Δ[1] : SSet.{2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          apply stdSimplex.ext; intro k
          change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
            ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (x.down.toOrderHom k)) = 1
          generalize ht : x.down.toOrderHom k = t
          fin_cases t <;> rfl
        · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
          rfl
      rw [h]
    have hCart : IsCartesianRectangle R := by
      refine ⟨hL.symm ▸ hPB, ?_⟩
      rw [hR]
      exact isPullbackSquare_snd_comp (squareRightEdge σ)
    have hEdge : rectangleRightEdge R = geometricMorphismEdge idPairTopos := by
      rw [rectangleRightEdge, hR, squareRightEdge, ← Category.assoc]
      have h : leftCylinderEndpoint 1 (Δ[1] : SSet.{2}) ≫ snd Δ[1] Δ[1] = 𝟙 Δ[1] := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [h, Category.id_comp, hRight]
    have hLA := isProperGeometricMorphism_id isInfinityTopos_pairTopos R hCart hEdge
    rw [hL] at hLA
    exact hNotLA hLA
  exact ⟨σ, hTop, hLeft, hRight, hBot, hNotLA, hNotPB⟩

end

end ProperGeometricMorphismsExamples
