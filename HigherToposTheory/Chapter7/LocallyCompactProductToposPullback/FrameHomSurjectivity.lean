module

public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.LocalicRepresentability
public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.SubterminalFinality

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.PresheafConeComparison
import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.FrameHomExtension
import all HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.FrameHomExtension
import all HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.LocalicRepresentability

/-!
# Frame-homomorphism surjectivity onto geometric morphisms `Z ⟶ Shv(X)`

Steps 4.4–4.5 of the frame-homomorphism surjectivity proof for
[HTT Proposition 7.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=771):
given the left-exact presheaf extension `Ltilde ⊣ Rtilde` built in `FrameHomExtension.lean`,
proves that `Rtilde` lands in `Shv(X)` via `PresheafConeComparison.exists_colimitComparison`,
`SmallSetLocality`, and meet-cofinality, and assembles `exists_geometricMorphism_of_frameHom`.

The meet-colimit cofinality strategy for covering sieves is inspired by Yonoha's mathematical notes
on Hub `#3372`
(`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-7941869111`
and
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3372#issuecomment-8026403030`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Order
  SSet TopologicalSpace
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CellLikeShapeEquivalence
open HigherToposTheory.SmallSetLocality
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial leftMappingSpace HasSimplicialHomotopyInverse
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.LocallyCompactProductToposPullback

universe u

noncomputable section

section CoveringSieveSheaf

variable {Z : SSet.{u + 1}}

private theorem functorSimplicialSetVertexEquiv_eq_of_const_uncurry {K Z : SSet.{u + 1}}
    (v : (functorSimplicialSet K Z) _⦋0⦌) (g : K ⟶ Z)
    (h : uncurry (SSet.const v) = fst K (Δ[0] : SSet.{u + 1}) ≫ g) :
    functorSimplicialSetVertexEquiv K Z v = g := by
  apply (functorSimplicialSetVertexEquiv K Z).symm.injective
  rw [Equiv.symm_apply_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [SSet.yonedaEquiv_symm_zero]
  exact h

set_option maxHeartbeats 1600000 in
/-- Step 4.4a-i: For each `v₀` in the covering sieve `S`, the second projection
`W × c(v₀) ⟶ c(v₀)` is an equivalence in `Z`, proved by meet-cofinality and preservation of
colimits in each variable. -/
private theorem isIso_snd_coveringSieve_vertex
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (Φobj : Opens X → SubterminalObject Z)
    (Ltilde' : presheaves (nerve (OpensSmall X)) ⟶ Z)
    (hLexTilde' : IsLeftExact Ltilde')
    (hLtilde'_yon : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      ∀ u : OpensSmall X,
        Nonempty (HomotopyCategory.mk (Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex u))) ≅
          HomotopyCategory.mk (Φobj (opensSmallOrderIso X u)).val))
    (U : Opens X) (S : Set (Opens X)) (hS : IsCoveringSieve U S)
    (q_S_fun : Join (posetSubBelow (· ∈ S) U) (Discrete PUnit.{u + 2}) ⥤
      ULift.{u + 1} (OpensSmall X))
    (hq_S_fun_left : ∀ v : posetSubBelow (· ∈ S) U,
      q_S_fun.obj (Join.left v) = ULift.up ((opensSmallOrderIso X).symm v.1))
    (eULiftA : nerve (ULift.{u + 1} (OpensSmall X)) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OpensSmall X)))
    (heULiftA_zero : ∀ u : OpensSmall X,
      eULiftA.hom.app (op ⦋0⦌) (nerveVertex (ULift.up u)) = ULift.up (nerveVertex u))
    (c : simplicialRightCone (nerve (posetSubBelow (· ∈ S) U)) ⟶ Z)
    (hc : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      IsColimitDiagram c)
    (hBaseC : simplicialRightConeDiagram.app (nerve (posetSubBelow (· ∈ S) U)) ≫ c =
      nerveMap (Join.inclLeft (posetSubBelow (· ∈ S) U) (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
        eULiftA.hom ≫ printedYonedaEmbedding (nerve (OpensSmall X)) ≫ Ltilde')
    (hc_val : ∀ v : posetSubBelow (· ∈ S) U,
      (simplicialRightConeDiagram.app (nerve (posetSubBelow (· ∈ S) U)) ≫ c).app (op ⦋0⦌)
        (nerveVertex v) =
        Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex ((opensSmallOrderIso X).symm v.1))))
    (b : Z ⊗ Z ⟶ (ihom (simplicialLeftCone binaryProductShape.{u + 1})).obj Z)
    (hb : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      IsBinaryProductFamily b)
    (hSep : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      BinaryProductPreservesColimitsSeparately (K := nerve (posetSubBelow (· ∈ S) U)) b)
    (hColZ : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      ∀ d : nerve (posetSubBelow (· ∈ S) U) ⟶ Z,
        ∃ c' : simplicialRightCone (nerve (posetSubBelow (· ∈ S) U)) ⟶ Z,
          simplicialRightConeDiagram.app (nerve (posetSubBelow (· ∈ S) U)) ≫ c' = d ∧
            IsColimitDiagram c')
    (v₀ : posetSubBelow (· ∈ S) U) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    let pW : (Z ⊗ Z) _⦋0⦌ :=
      (SSet.yonedaEquiv (simplicialRightConePoint.app (nerve (posetSubBelow (· ∈ S) U)) ≫ c),
        (simplicialRightConeDiagram.app (nerve (posetSubBelow (· ∈ S) U)) ≫ c).app (op ⦋0⦌)
          (nerveVertex v₀))
    IsIso (homMk (limitConeLeg (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pW))
      ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))) := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let A := nerve (OpensSmall X)
  let : A.Quasicategory := (isNCategory_zero_nerve (OpensSmall X)).quasicategory
  let Ssub := posetSubBelow (· ∈ S) U
  let K : SSet.{u + 1} := nerve Ssub
  let W : Z _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  let prodApex : Z ⊗ Z ⟶ Z :=
    b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) Z
  let cv₀ : Z _⦋0⦌ := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveVertex v₀)
  let pW : (Z ⊗ Z) _⦋0⦌ := (W, cv₀)
  let c₁ : simplicialRightCone K ⟶ Z :=
    c ≫ lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const cv₀) ≫ prodApex
  have hc₁ : IsColimitDiagram c₁ := hSep.1 (SSet.const cv₀) c hc
  let Sle := { v : Ssub // v.1 ≤ v₀.1 }
  let rMeet : Ssub →o Sle :=
    { toFun := fun v ↦ ⟨⟨v.1 ⊓ v₀.1, inf_le_left.trans v.2.1, hS.1 inf_le_left v.2.2⟩, inf_le_right⟩
      monotone' := fun _ _ h ↦ inf_le_inf_right v₀.1 h }
  have hCofR : IsCofinal (nerveMap rMeet.monotone.functor) := by
    refine (isCofinal_nerveMap_iff rMeet.monotone.functor).2 fun w ↦ ?_
    let initObj : StructuredArrow w rMeet.monotone.functor :=
      StructuredArrow.mk (Y := w.1) (homOfLE (le_inf le_rfl w.2))
    have hInit : Limits.IsInitial initObj :=
      Limits.IsInitial.ofUniqueHom (fun s ↦ StructuredArrow.homMk
        (homOfLE (show initObj.right ≤ s.right from (leOfHom s.hom : w.1 ≤ s.right.1 ⊓ v₀.1).trans inf_le_left))
        (Subsingleton.elim _ _))
        fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
    exact isWeaklyContractible_nerve_of_isInitial hInit
  let topLe : Sle := ⟨v₀, le_rfl⟩
  have hCofTop : IsCofinal (SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) := by
    let fTop : Discrete PUnit.{u + 2} ⥤ Sle := (Functor.const _).obj topLe
    have hEq : (SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) =
        stdZeroIsoNervePUnit.hom ≫ nerveMap fTop := by
      apply nerve_poset_hom_ext; intro _; rfl
    rw [hEq]
    refine IsCofinal.comp (isCofinal_of_isIso stdZeroIsoNervePUnit.hom) ?_
    refine (isCofinal_nerveMap_iff fTop).2 fun w ↦ ?_
    let initObj : StructuredArrow w fTop := StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (homOfLE w.2)
    have hInit : Limits.IsInitial initObj :=
      Limits.IsInitial.ofUniqueHom (fun s ↦ StructuredArrow.homMk
        (eqToHom (Subsingleton.elim _ _)) (Subsingleton.elim _ _))
        fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
    exact isWeaklyContractible_nerve_of_isInitial hInit
  let coconeLeFun : Join Sle (Discrete PUnit.{u + 2}) ⥤ Ssub :=
    { obj := fun x ↦
        match x with
        | Join.left w => w.1
        | Join.right _ => v₀
      map := fun {x y} f ↦ by
        cases x with
        | left w =>
          cases y with
          | left w' => exact homOfLE (leOfHom f.down)
          | right _ => exact homOfLE w.2
        | right _ =>
          cases y with
          | left _ => exact f.elim
          | right _ => exact 𝟙 _
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let jSle : simplicialJoinBifunctor.obj (nerve Sle, nerve (Discrete PUnit.{u + 2})) ⟶
      nerve (Join Sle (Discrete PUnit.{u + 2})) :=
    (LeanFormalizations.Quasicategories.nerveJoinIso Sle (Discrete PUnit.{u + 2})).inv
  let coconeLe : simplicialJoinBifunctor.obj (nerve Sle, (Δ[0] : SSet.{u + 1})) ⟶ K :=
    simplicialJoinBifunctor.map (𝟙 (nerve Sle) ×ₘ stdZeroIsoNervePUnit.hom) ≫
      jSle ≫ nerveMap coconeLeFun
  let c₂ : simplicialRightCone K ⟶ Z :=
    simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      coconeLe ≫ (simplicialRightConeDiagram.app K ≫ c)
  have hc₂ : IsColimitDiagram c₂ := by
    refine (isColimitDiagram_restrict_iff hCofR _).1 ?_
    refine (isColimitDiagram_restrict_iff hCofTop _).2 ?_
    have hDeg : simplicialJoinBifunctor.map
        ((SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
        coconeLe ≫ (simplicialRightConeDiagram.app K ≫ c) =
        SSet.const cv₀ := by
      have hK : simplicialJoinBifunctor.map
          ((SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫ coconeLe =
          SSet.const (nerveVertex v₀) := by
        apply nerve_poset_hom_ext
        intro x
        have h0Id : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u + 1}) _⦋0⦌) =
            stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) x with
          ⟨a, rfl⟩ | ⟨a, rfl⟩
        · have ha : a = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          subst ha
          have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map
                ((SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) ×ₘ
                  𝟙 (Δ[0] : SSet.{u + 1})) ≫ coconeLe =
              SSet.const (nerveVertex v₀) := by
            have h1 : simplicialJoinInl (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫ coconeLe =
                nerveMap (Join.inclLeft Sle (Discrete PUnit.{u + 2}) ⋙ coconeLeFun) := by
              calc simplicialJoinInl (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫ coconeLe
                  = ((simplicialJoinInl (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫
                      simplicialJoinBifunctor.map (𝟙 (nerve Sle) ×ₘ stdZeroIsoNervePUnit.hom)) ≫
                      jSle) ≫ nerveMap coconeLeFun := by
                    dsimp only [coconeLe]; simp only [Category.assoc]
                _ = (nerveMap (Join.inclLeft Sle (Discrete PUnit.{u + 2}))) ≫
                      nerveMap coconeLeFun := by
                    rw [simplicialJoinInl_naturality, Category.id_comp]
                    exact congrArg (· ≫ nerveMap coconeLeFun)
                      (LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _)
                _ = _ := nerveMap_comp _ _
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, h1, SSet.const_comp]
            exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
          have hY := congrArg SSet.yonedaEquiv hInl
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hY
          have hC : (SSet.const (nerveVertex v₀) : simplicialJoinBifunctor.obj (Δ[0], Δ[0]) ⟶ K).app
              (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).app
                (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = nerveVertex v₀ :=
            ComposableArrows.ext₀ rfl
          rw [hC, ← h0Id]; exact hY
        · have ha : a = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
          subst ha
          have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map
                ((SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) ×ₘ
                  𝟙 (Δ[0] : SSet.{u + 1})) ≫ coconeLe =
              SSet.const (nerveVertex v₀) := by
            have h1 : simplicialJoinInr (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫ coconeLe =
                stdZeroIsoNervePUnit.hom ≫
                  nerveMap (Join.inclRight Sle (Discrete PUnit.{u + 2}) ⋙ coconeLeFun) := by
              calc simplicialJoinInr (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫ coconeLe
                  = ((simplicialJoinInr (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫
                      simplicialJoinBifunctor.map (𝟙 (nerve Sle) ×ₘ stdZeroIsoNervePUnit.hom)) ≫
                      jSle) ≫ nerveMap coconeLeFun := by
                    dsimp only [coconeLe]; simp only [Category.assoc]
                _ = (stdZeroIsoNervePUnit.hom ≫
                      nerveMap (Join.inclRight Sle (Discrete PUnit.{u + 2}))) ≫
                      nerveMap coconeLeFun := by
                    rw [simplicialJoinInr_naturality, Category.assoc]
                    exact congrArg (fun m ↦ (stdZeroIsoNervePUnit.hom ≫ m) ≫ nerveMap coconeLeFun)
                      (LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _)
                _ = _ := by rw [Category.assoc, nerveMap_comp]
            rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, h1]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            exact ComposableArrows.ext₀ rfl
          have hY := congrArg SSet.yonedaEquiv hInr
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hY
          have hC : (SSet.const (nerveVertex v₀) : simplicialJoinBifunctor.obj (Δ[0], Δ[0]) ⟶ K).app
              (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).app
                (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = nerveVertex v₀ :=
            ComposableArrows.ext₀ rfl
          rw [hC, ← h0Id]; exact hY
      rw [← Category.assoc, hK, SSet.const_comp]
    change IsColimitDiagram (simplicialJoinBifunctor.map
        ((SSet.const (nerveVertex topLe) : (Δ[0] : SSet.{u + 1}) ⟶ nerve Sle) ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
        coconeLe ≫ (simplicialRightConeDiagram.app K ≫ c))
    rw [hDeg]
    exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) cv₀
  let f₁ : K ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z :=
    lift (simplicialRightConeDiagram.app K ≫ c)
      (stdSimplex.isTerminalObj₀.from K ≫ SSet.const cv₀) ≫ b
  let meetConeFun : Ssub × BinaryConePoset.{u} ⥤ ULift.{u + 1} (OpensSmall X) :=
    { obj := fun p ↦
        match p.2.down with
        | BinaryConePosetCore.bot => ULift.up ((opensSmallOrderIso X).symm (p.1.1 ⊓ v₀.1))
        | BinaryConePosetCore.left => ULift.up ((opensSmallOrderIso X).symm p.1.1)
        | BinaryConePosetCore.right => ULift.up ((opensSmallOrderIso X).symm v₀.1)
      map := fun {p q} f ↦ by
        rcases p with ⟨v₁, ⟨x₁⟩⟩; rcases q with ⟨v₂, ⟨x₂⟩⟩
        have hv : v₁.1 ≤ v₂.1 := leOfHom f.1
        cases x₁ with
        | bot =>
          cases x₂ with
          | bot => exact homOfLE (ULift.up_le.2 ((opensSmallOrderIso X).symm.monotone (inf_le_inf_right v₀.1 hv)))
          | left => exact homOfLE (ULift.up_le.2 ((opensSmallOrderIso X).symm.monotone (inf_le_left.trans hv)))
          | right => exact homOfLE (ULift.up_le.2 ((opensSmallOrderIso X).symm.monotone inf_le_right))
        | left =>
          cases x₂ with
          | bot => exact (leOfHom f.2).elim
          | left => exact homOfLE (ULift.up_le.2 ((opensSmallOrderIso X).symm.monotone hv))
          | right => exact (leOfHom f.2).elim
        | right =>
          cases x₂ with
          | bot => exact (leOfHom f.2).elim
          | left => exact (leOfHom f.2).elim
          | right => exact 𝟙 _
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let prodToNerve : K ⊗ nerve BinaryConePoset.{u} ⟶ nerve (Ssub × BinaryConePoset.{u}) :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦
        { obj := fun i ↦ (p.1.obj i, p.2.obj i)
          map := fun h ↦ (p.1.map h, p.2.map h)
          map_id := fun _ ↦ Prod.ext (p.1.map_id _) (p.2.map_id _)
          map_comp := fun _ _ ↦ Prod.ext (p.1.map_comp _ _) (p.2.map_comp _ _) }
      naturality := fun _ _ _ ↦ by
        ext ⟨p₁, p₂⟩
        exact ComposableArrows.ext (fun _ ↦ rfl)
          (fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  let eProdNerve : (simplicialLeftCone binaryProductShape.{u + 1}) ⊗ K ⟶
      nerve (Ssub × BinaryConePoset.{u}) :=
    (β_ _ K).hom ≫ (𝟙 K ⊗ₘ binaryConePosetNerveIso.hom) ≫ prodToNerve
  have hProdApp (a : (simplicialLeftCone binaryProductShape.{u + 1}) _⦋0⦌) (k : K _⦋0⦌) :
      (lift (SSet.const a) (𝟙 K) ≫ eProdNerve).app (op ⦋0⦌) k =
        prodToNerve.app (op ⦋0⦌) ((k, binaryConePosetNerveIso.hom.app (op ⦋0⦌) a) :
          (K ⊗ nerve BinaryConePoset.{u}) _⦋0⦌) := by
    dsimp only [eProdNerve]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : (lift (SSet.const a) (𝟙 K) ≫ (β_ _ K).hom) ≫ (𝟙 K ⊗ₘ binaryConePosetNerveIso.hom) =
        lift (𝟙 K) (SSet.const (binaryConePosetNerveIso.hom.app (op ⦋0⦌) a)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, Category.comp_id, Category.assoc, braiding_hom_fst,
          lift_snd, lift_fst]
      · rw [Category.assoc, tensorHom_snd, Category.assoc, braiding_hom_snd_assoc,
          lift_fst_assoc, SSet.const_comp, lift_snd]
    rw [h1]
    have hC : (SSet.const (binaryConePosetNerveIso.hom.app (op ⦋0⦌) a) :
        K ⟶ nerve BinaryConePoset.{u}).app (op ⦋0⦌) k =
        binaryConePosetNerveIso.hom.app (op ⦋0⦌) a := by
      exact ComposableArrows.ext₀ rfl
    exact congrArg (prodToNerve.app (op ⦋0⦌)) (Prod.ext rfl hC)
  let f₂ : K ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z :=
    curry (eProdNerve ≫ nerveMap meetConeFun ≫ eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde')
  have hf₂_lim : ∀ k : K _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv (simplicialLeftCone binaryProductShape.{u + 1}) Z
        (f₂.app (op ⦋0⦌) k)) := by
    intro k
    obtain ⟨v, rfl⟩ : ∃ v : Ssub, nerveVertex v = k := ⟨k.obj 0, ComposableArrows.ext₀ rfl⟩
    let qPre : simplicialLeftCone binaryProductShape.{u + 1} ⟶ presheaves A :=
      lift (𝟙 _) (SSet.const (nerveVertex v)) ≫ eProdNerve ≫ nerveMap meetConeFun ≫
        eULiftA.hom ≫ printedYonedaEmbedding A
    have hEqVal : functorSimplicialSetVertexEquiv (simplicialLeftCone binaryProductShape.{u + 1}) Z
        (f₂.app (op ⦋0⦌) (nerveVertex v)) = qPre ≫ Ltilde' := by
      refine functorSimplicialSetVertexEquiv_eq_of_const_uncurry (f₂.app (op ⦋0⦌) (nerveVertex v)) _ ?_
      have hf2 : SSet.const (f₂.app (op ⦋0⦌) (nerveVertex v)) =
          (SSet.const (nerveVertex v) : (Δ[0] : SSet.{u + 1}) ⟶ K) ≫ f₂ :=
        (SSet.const_comp (nerveVertex v) f₂).symm
      rw [hf2, uncurry_natural_left]
      dsimp only [f₂, qPre]
      rw [uncurry_curry]
      have hL : (simplicialLeftCone binaryProductShape.{u + 1}) ◁ SSet.const (nerveVertex v) =
          fst _ (Δ[0] : SSet.{u + 1}) ≫ lift (𝟙 _) (SSet.const (nerveVertex v)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
        · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]
      rw [hL]
      simp only [Category.assoc]; rfl
    rw [hEqVal]
    have hqPre_lim : IsLimitDiagram qPre :=
      isLimitDiagram_meetCone_printedPresheaves
        ((opensSmallOrderIso X).symm v.1) ((opensSmallOrderIso X).symm v₀.1) qPre
        (by
          dsimp only [limitConeApex, qPre, eProdNerve]
          have h1 : (opensSmallOrderIso X ((opensSmallOrderIso X).symm v.1)) ⊓
              (opensSmallOrderIso X ((opensSmallOrderIso X).symm v₀.1)) = v.1 ⊓ v₀.1 := by
            rw [(opensSmallOrderIso X).apply_symm_apply, (opensSmallOrderIso X).apply_symm_apply]
          rw [h1]
          change ((eULiftA.hom ≫ printedYonedaEmbedding A).app (op ⦋0⦌)
            ((nerveMap meetConeFun).app (op ⦋0⦌) (prodToNerve.app (op ⦋0⦌)
              (nerveVertex v, binaryConePosetNerveIso.hom.app (op ⦋0⦌)
                (simplicialLeftConeVertex binaryProductShape.{u + 1}))))) = _
          rw [binaryConePosetNerveIso_hom_vertex]
          change (printedYonedaEmbedding A).app (op ⦋0⦌) (eULiftA.hom.app (op ⦋0⦌)
            (nerveVertex (ULift.up ((opensSmallOrderIso X).symm (v.1 ⊓ v₀.1))))) = _
          rw [heULiftA_zero])
        (by
          dsimp only [qPre, eProdNerve]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          change ((eULiftA.hom ≫ printedYonedaEmbedding A).app (op ⦋0⦌)
            ((nerveMap meetConeFun).app (op ⦋0⦌) (prodToNerve.app (op ⦋0⦌)
              (nerveVertex v, binaryConePosetNerveIso.hom.app (op ⦋0⦌)
                (binaryProductFoot false))))) = _
          rw [binaryConePosetNerveIso_hom_foot false]
          change (printedYonedaEmbedding A).app (op ⦋0⦌) (eULiftA.hom.app (op ⦋0⦌)
            (nerveVertex (ULift.up ((opensSmallOrderIso X).symm v.1)))) = _
          rw [heULiftA_zero])
        (by
          dsimp only [qPre, eProdNerve]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          change ((eULiftA.hom ≫ printedYonedaEmbedding A).app (op ⦋0⦌)
            ((nerveMap meetConeFun).app (op ⦋0⦌) (prodToNerve.app (op ⦋0⦌)
              (nerveVertex v, binaryConePosetNerveIso.hom.app (op ⦋0⦌)
                (binaryProductFoot true))))) = _
          rw [binaryConePosetNerveIso_hom_foot true]
          change (printedYonedaEmbedding A).app (op ⦋0⦌) (eULiftA.hom.app (op ⦋0⦌)
            (nerveVertex (ULift.up ((opensSmallOrderIso X).symm v₀.1)))) = _
          rw [heULiftA_zero])
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_functorSpaces _) Ltilde').1 hLexTilde'
      binaryProductShape.{u + 1} qPre hqPre_lim
  have hFootEq : ∀ i : Bool, f₁ ≫ evalAtVertex (binaryProductFoot i) Z =
      f₂ ≫ evalAtVertex (binaryProductFoot i) Z := by
    intro i
    cases i
    · dsimp only [f₁]
      rw [Category.assoc, hb.fst_eq, lift_fst, hBaseC]
      dsimp only [f₂]
      rw [comp_evalAtVertex, uncurry_curry]
      have hEqM : lift (SSet.const (binaryProductFoot false)) (𝟙 K) ≫ eProdNerve ≫
          nerveMap meetConeFun =
          nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) := by
        apply nerve_poset_hom_ext; intro k
        rw [← Category.assoc]
        change (nerveMap meetConeFun).app (op ⦋0⦌)
          ((lift (SSet.const (binaryProductFoot false)) (𝟙 K) ≫ eProdNerve).app (op ⦋0⦌) k) = _
        have hP0 : (lift (SSet.const (binaryProductFoot false)) (𝟙 K) ≫ eProdNerve).app (op ⦋0⦌) k =
            prodToNerve.app (op ⦋0⦌) ((k, nerveVertex ⟨BinaryConePosetCore.left⟩) :
              (K ⊗ nerve BinaryConePoset.{u}) _⦋0⦌) := by
          rw [hProdApp]
          exact congrArg (prodToNerve.app (op ⦋0⦌)) (Prod.ext rfl (binaryConePosetNerveIso_hom_foot false))
        rw [hP0]
        exact ComposableArrows.ext₀ (hq_S_fun_left (k.obj 0)).symm
      calc (nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun)) ≫
            eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde'
          = (lift (SSet.const (binaryProductFoot false)) (𝟙 K) ≫ eProdNerve ≫
              nerveMap meetConeFun) ≫ eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde' := by
            rw [hEqM]
        _ = _ := by simp only [Category.assoc]
    · dsimp only [f₁]
      rw [Category.assoc, hb.snd_eq, lift_snd]
      dsimp only [f₂]
      rw [comp_evalAtVertex, uncurry_curry]
      have hCv₀ : stdSimplex.isTerminalObj₀.from K ≫ SSet.const cv₀ =
          (SSet.const (nerveVertex v₀) : K ⟶ K) ≫
            nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
            eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde' := by
        rw [SSet.comp_const, ← hBaseC, SSet.const_comp]
      rw [hCv₀]
      have hEqM : lift (SSet.const (binaryProductFoot true)) (𝟙 K) ≫ eProdNerve ≫
          nerveMap meetConeFun =
          (SSet.const (nerveVertex v₀) : K ⟶ K) ≫
            nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) := by
        apply nerve_poset_hom_ext; intro k
        rw [← Category.assoc]
        change (nerveMap meetConeFun).app (op ⦋0⦌)
          ((lift (SSet.const (binaryProductFoot true)) (𝟙 K) ≫ eProdNerve).app (op ⦋0⦌) k) = _
        have hP0 : (lift (SSet.const (binaryProductFoot true)) (𝟙 K) ≫ eProdNerve).app (op ⦋0⦌) k =
            prodToNerve.app (op ⦋0⦌) ((k, nerveVertex ⟨BinaryConePosetCore.right⟩) :
              (K ⊗ nerve BinaryConePoset.{u}) _⦋0⦌) := by
          rw [hProdApp]
          exact congrArg (prodToNerve.app (op ⦋0⦌)) (Prod.ext rfl (binaryConePosetNerveIso_hom_foot true))
        rw [hP0]
        exact ComposableArrows.ext₀ (hq_S_fun_left v₀).symm
      calc (SSet.const (nerveVertex v₀) : K ⟶ K) ≫
            nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
            eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde'
          = ((SSet.const (nerveVertex v₀) : K ⟶ K) ≫
              nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun)) ≫
            eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde' := by simp only [Category.assoc]
        _ = (lift (SSet.const (binaryProductFoot true)) (𝟙 K) ≫ eProdNerve ≫
              nerveMap meetConeFun) ≫ eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde' := by
            rw [hEqM]
        _ = _ := by simp only [Category.assoc]
  have hf₁_lim : ∀ k : K _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv (simplicialLeftCone binaryProductShape.{u + 1}) Z
        (f₁.app (op ⦋0⦌) k)) := fun k ↦
    hb.isLimit ((lift (simplicialRightConeDiagram.app K ≫ c)
      (stdSimplex.isTerminalObj₀.from K ≫ SSet.const cv₀)).app (op ⦋0⦌) k)
  have hAreApex := areHomotopic_binaryProductApex (f := f₁) (f' := f₂)
    hf₁_lim hf₂_lim hFootEq
  have hBase₁ : f₁ ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) Z =
      simplicialRightConeDiagram.app K ≫ c₁ := by
    have hLift : lift (simplicialRightConeDiagram.app K ≫ c)
          (stdSimplex.isTerminalObj₀.from K ≫ SSet.const cv₀) =
        (simplicialRightConeDiagram.app K ≫ c) ≫
          lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const cv₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, lift_fst, Category.comp_id]
      · rw [lift_snd, Category.assoc, lift_snd, ← Category.assoc, SSet.comp_const, SSet.comp_const]
    calc f₁ ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) Z
        = lift (simplicialRightConeDiagram.app K ≫ c)
            (stdSimplex.isTerminalObj₀.from K ≫ SSet.const cv₀) ≫ prodApex := by
          dsimp only [f₁, prodApex]; rw [Category.assoc]
      _ = ((simplicialRightConeDiagram.app K ≫ c) ≫
            lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const cv₀)) ≫ prodApex :=
          congrArg (· ≫ prodApex) hLift
      _ = simplicialRightConeDiagram.app K ≫ c₁ := by
          dsimp only [c₁]; simp only [Category.assoc]
  have hBase₂ : f₂ ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) Z =
      simplicialRightConeDiagram.app K ≫ c₂ := by
    dsimp only [f₂, c₂]
    rw [comp_evalAtVertex, uncurry_curry, hBaseC]
    have hEqM : lift (SSet.const (simplicialLeftConeVertex binaryProductShape)) (𝟙 K) ≫
        eProdNerve ≫ nerveMap meetConeFun =
        simplicialRightConeDiagram.app K ≫
          simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          coconeLe ≫ nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) := by
      apply nerve_poset_hom_ext; intro k
      rw [← Category.assoc]
      change (nerveMap meetConeFun).app (op ⦋0⦌)
        ((lift (SSet.const (simplicialLeftConeVertex binaryProductShape)) (𝟙 K) ≫
          eProdNerve).app (op ⦋0⦌) k) = _
      have hP0 : (lift (SSet.const (simplicialLeftConeVertex binaryProductShape)) (𝟙 K) ≫
          eProdNerve).app (op ⦋0⦌) k =
          prodToNerve.app (op ⦋0⦌) ((k, nerveVertex ⟨BinaryConePosetCore.bot⟩) :
            (K ⊗ nerve BinaryConePoset.{u}) _⦋0⦌) := by
        rw [hProdApp]
        exact congrArg (prodToNerve.app (op ⦋0⦌)) (Prod.ext rfl binaryConePosetNerveIso_hom_vertex)
      have hCoc : simplicialRightConeDiagram.app K ≫
          simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          coconeLe =
          nerveMap (rMeet.monotone.functor ⋙ Join.inclLeft Sle (Discrete PUnit.{u + 2}) ⋙
            coconeLeFun) := by
        have hNat : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
            nerveMap rMeet.monotone.functor ≫ simplicialJoinInl (nerve Sle) (Δ[0] : SSet.{u + 1}) :=
          simplicialJoinInl_naturality (nerveMap rMeet.monotone.functor) (𝟙 (Δ[0] : SSet.{u + 1}))
        have hJ : (simplicialJoinInl (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 (nerve Sle) ×ₘ stdZeroIsoNervePUnit.hom)) ≫ jSle =
            nerveMap (Join.inclLeft Sle (Discrete PUnit.{u + 2})) := by
          rw [simplicialJoinInl_naturality, Category.id_comp]
          exact LeanFormalizations.Quasicategories.nerveJoinIso_inl Sle (Discrete PUnit.{u + 2})
        calc simplicialRightConeDiagram.app K ≫
              simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
              coconeLe
            = (nerveMap rMeet.monotone.functor ≫
                ((simplicialJoinInl (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫
                  simplicialJoinBifunctor.map (𝟙 (nerve Sle) ×ₘ stdZeroIsoNervePUnit.hom)) ≫
                  jSle)) ≫ nerveMap coconeLeFun := by
              change (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
                coconeLe = _
              rw [hNat]; dsimp only [coconeLe]; simp only [Category.assoc]
          _ = (nerveMap rMeet.monotone.functor ≫ nerveMap (Join.inclLeft Sle (Discrete PUnit.{u + 2}))) ≫
                nerveMap coconeLeFun := by rw [hJ]
          _ = _ := by rw [nerveMap_comp, nerveMap_comp]; rfl
      have hRhs : simplicialRightConeDiagram.app K ≫
          simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          coconeLe ≫ nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) =
          nerveMap (rMeet.monotone.functor ⋙ Join.inclLeft Sle (Discrete PUnit.{u + 2}) ⋙
            coconeLeFun ⋙ Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) := by
        calc _ = (simplicialRightConeDiagram.app K ≫
              simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
              coconeLe) ≫
              nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) := by
              exact (congrArg (simplicialRightConeDiagram.app K ≫ ·)
                (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
          _ = _ := by rw [hCoc, nerveMap_comp]; rfl
      rw [hP0, hRhs]
      exact ComposableArrows.ext₀ (hq_S_fun_left (rMeet (k.obj 0)).1).symm
    calc lift (SSet.const (simplicialLeftConeVertex binaryProductShape)) (𝟙 K) ≫
          eProdNerve ≫ nerveMap meetConeFun ≫ eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde'
        = (lift (SSet.const (simplicialLeftConeVertex binaryProductShape)) (𝟙 K) ≫
            eProdNerve ≫ nerveMap meetConeFun) ≫ eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde' := by
          simp only [Category.assoc]
      _ = _ := by
          rw [hEqM]
          exact (Category.assoc _ _ _).trans
            (congrArg (simplicialRightConeDiagram.app K ≫ ·)
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  rw [hBase₁, hBase₂] at hAreApex
  obtain ⟨isoW⟩ := colimit_apices_iso_of_areHomotopic hColZ hc₁ hc₂ hAreApex
  have hAp₁ : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c₁) =
      limitConeApex (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pW)) := by
    dsimp only [c₁, prodApex]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change (evalAtVertex (simplicialLeftConeVertex binaryProductShape) Z).app (op ⦋0⦌)
      (b.app (op ⦋0⦌) ((lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const cv₀)).app
        (op ⦋0⦌) W)) = _
    have hPair : (lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const cv₀)).app
        (op ⦋0⦌) W = pW := by
      have hF : (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z) ≫
          lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const cv₀) =
          SSet.const pW := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id]; exact (SSet.const_comp pW (fst Z Z)).symm
        · rw [Category.assoc, lift_snd, ← Category.assoc, SSet.comp_const]
          exact (SSet.const_comp pW (snd Z Z)).symm
      have hY := congrArg SSet.yonedaEquiv hF
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hY
    rw [hPair]
    have hP : b.app (op ⦋0⦌) pW = functionSpaceVertexEquiv _ Z
        (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pW)) :=
      (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv _ Z) _).symm.trans
        (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ Z _)
    rw [hP, evalAtVertex_app_functionSpaceVertexEquiv]
    exact (SSet.yonedaEquiv_comp _ _).symm
  have hAp₂ : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c₂) = cv₀ := by
    dsimp only [c₂]
    have hPt : (simplicialRightConePoint.app K ≫
        simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
        coconeLe = SSet.const (nerveVertex v₀) := by
      have hNat : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
          simplicialJoinInr (nerve Sle) (Δ[0] : SSet.{u + 1}) :=
        (simplicialJoinInr_naturality (nerveMap rMeet.monotone.functor) (𝟙 (Δ[0] : SSet.{u + 1}))).trans
          (Category.id_comp _)
      change (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
        coconeLe = _
      rw [hNat]
      calc simplicialJoinInr (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫ coconeLe
          = ((simplicialJoinInr (nerve Sle) (Δ[0] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map (𝟙 (nerve Sle) ×ₘ stdZeroIsoNervePUnit.hom)) ≫
              jSle) ≫ nerveMap coconeLeFun := by
            dsimp only [coconeLe]; simp only [Category.assoc]
        _ = (stdZeroIsoNervePUnit.hom ≫
              nerveMap (Join.inclRight Sle (Discrete PUnit.{u + 2}))) ≫
              nerveMap coconeLeFun := by
            rw [simplicialJoinInr_naturality, Category.assoc]
            exact congrArg (fun m ↦ (stdZeroIsoNervePUnit.hom ≫ m) ≫ nerveMap coconeLeFun)
              (LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _)
        _ = SSet.const (nerveVertex v₀) := by
            rw [Category.assoc, nerveMap_comp]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            exact ComposableArrows.ext₀ rfl
    change SSet.yonedaEquiv (((simplicialRightConePoint.app K ≫
        simplicialJoinBifunctor.map (nerveMap rMeet.monotone.functor ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
        coconeLe) ≫ (simplicialRightConeDiagram.app K ≫ c)) = cv₀
    rw [hPt, SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨isoCv₀⟩ := hLtilde'_yon ((opensSmallOrderIso X).symm v₀.1)
  have hCv₀_trunc : IsTruncatedObject (-1) cv₀ := by
    dsimp only [cv₀]; rw [hc_val v₀]
    exact (isTruncatedObject_iff_of_iso isoCv₀ (-1)).2 (Φobj _).property
  have hProd_trunc : IsTruncatedObject (-1)
      (limitConeApex (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pW))) :=
    (isTruncatedObject_iff_of_iso
      (eqToIso (congrArg HomotopyCategory.mk hAp₁.symm) ≪≫ isoW ≪≫
        eqToIso (congrArg HomotopyCategory.mk hAp₂)) (-1)).2 hCv₀_trunc
  let qW : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u + 1}), binaryProductShape.{u + 1}) ⟶ Z :=
    functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pW)
  let eB : nerve (Discrete (ULift.{u + 1} Bool)) ≅ binaryProductShape.{u + 1} :=
    (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)) ≪≫
      { hom := Sigma.desc fun b ↦ if b.down then coprod.inr else coprod.inl
        inv := coprod.desc
          (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨false⟩)
          (Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨true⟩)
        hom_inv_id := by apply Sigma.hom_ext; rintro ⟨_ | _⟩ <;> simp
        inv_hom_id := by apply coprod.hom_ext <;> simp }
  let qW' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom) ≫ qW
  have hqW'_lim : IsProductDiagram qW' :=
    (isLimitDiagram_precomp_iso_iff eB qW).2 (hb.isLimit pW)
  have hConstB (i : Bool) : (SSet.const (discreteVertex (⟨i⟩ : ULift.{u + 1} Bool)) :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫ eB.hom =
      if i then coprod.inr else coprod.inl := by
    have h1 : (SSet.const (discreteVertex (⟨i⟩ : ULift.{u + 1} Bool)) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
        (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom =
        Sigma.ι (fun _ : ULift.{u + 1} Bool ↦ (Δ[0] : SSet.{u + 1})) ⟨i⟩ :=
      (Iso.eq_comp_inv _).1 ((SSet.yonedaEquiv_symm_zero _).symm.trans
        (discreteNerveIsoCoproduct_inv_comp_ι _ _).symm)
    change (SSet.const (discreteVertex (⟨i⟩ : ULift.{u + 1} Bool)) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
        (discreteNerveIsoCoproduct (ULift.{u + 1} Bool)).hom ≫
        Sigma.desc (fun b : ULift.{u + 1} Bool ↦ if b.down then coprod.inr else coprod.inl) = _
    rw [← Category.assoc, h1, colimit.ι_desc]; rfl
  have hFootW (i : Bool) : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ qW').app (op ⦋0⦌)
      (discreteVertex ⟨i⟩) = if i then cv₀ else W := by
    have hStep : (SSet.const (discreteVertex (⟨i⟩ : ULift.{u + 1} Bool)) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool))) ≫
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) _ ≫ qW' =
        ((if i then coprod.inr else coprod.inl) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1}) ≫ qW := by
      dsimp only [qW']
      rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        ← Category.assoc, ← Category.assoc, hConstB i]
    have hY := congrArg SSet.yonedaEquiv hStep
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at hY
    rw [hY]
    let foot : (simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u + 1}), binaryProductShape.{u + 1})) _⦋0⦌ :=
      binaryProductFoot i
    have hP : b.app (op ⦋0⦌) pW = functionSpaceVertexEquiv _ Z qW :=
      (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv _ Z) _).symm.trans
        (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ Z _)
    have hEv : qW.app (op ⦋0⦌) foot =
        (evalAtVertex foot Z).app (op ⦋0⦌) (b.app (op ⦋0⦌) pW) := by
      rw [hP, evalAtVertex_app_functionSpaceVertexEquiv]
    change qW.app (op ⦋0⦌) foot = _
    rw [hEv]
    cases i
    · exact congrArg (fun m : Z ⊗ Z ⟶ Z ↦ m.app (op ⦋0⦌) pW) hb.fst_eq
    · exact congrArg (fun m : Z ⊗ Z ⟶ Z ↦ m.app (op ⦋0⦌) pW) hb.snd_eq
  let ιv₀ : Z.Edge cv₀ W := joinConeLeg c (nerveVertex v₀)
  obtain ⟨sec, hsec⟩ := hqW'_lim.exists_comp_leg (w := cv₀) fun i ↦
    match i with
    | ⟨false⟩ => homMk ιv₀ ≫ eqToHom (congrArg HomotopyCategory.mk (hFootW false).symm)
    | ⟨true⟩ => 𝟙 _ ≫ eqToHom (congrArg HomotopyCategory.mk (hFootW true).symm)
  have hEqApW : limitConeApex qW' = limitConeApex qW := by
    dsimp only [limitConeApex, qW']
    congr 1
    change (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} Bool))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom)) ≫ qW =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ qW
    rw [simplicialJoinInl_naturality, Category.id_comp]
  have hSndLegEq : (limitConeLeg qW' (discreteVertex ⟨true⟩)).edge =
      (limitConeLeg qW ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge := by
    rw [limitConeLeg_edge, limitConeLeg_edge]
    congr 1
    dsimp only [qW']
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
    have hMap : ((𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const (discreteVertex (⟨true⟩ : ULift.{u + 1} Bool)) :
            (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} Bool)))) ≫
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eB.hom)) =
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶
            binaryProductShape.{u + 1}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
            (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1})) := by
      rw [prod_comp, Category.id_comp, hConstB true]
      congr 1
      symm
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      exact congrArg ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _).symm)
    rw [hMap]
  have hSubEnd : Subsingleton (HomotopyCategory.mk (limitConeApex qW') ⟶
      HomotopyCategory.mk (limitConeApex qW')) := by
    have htr := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1)
      (limitConeApex qW') (limitConeApex qW')).1 (hEqApW ▸ hProd_trunc _)
    exact ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv _ _).symm.trans
      (realizationComponentEquiv _)).subsingleton_congr.mpr (htr.1 (by decide))
  have hSecSnd : (sec ≫ homMk (limitConeLeg qW' (discreteVertex ⟨true⟩))) =
      eqToHom (congrArg HomotopyCategory.mk (hFootW true).symm) := by
    simpa using hsec ⟨true⟩
  have hIsoQ' : IsIso (homMk (limitConeLeg qW' (discreteVertex ⟨true⟩))) :=
    ⟨eqToHom (congrArg HomotopyCategory.mk (hFootW true)) ≫ sec,
      Subsingleton.elim _ _,
      by rw [Category.assoc, hSecSnd, eqToHom_trans, eqToHom_refl]⟩
  exact isIso_homMk_of_edge_eq _ _ hSndLegEq hIsoQ'

set_option maxHeartbeats 1200000 in
/-- Step 4.4a: For any covering sieve `S` on `U : Opens X`, the colimit comparison edge
`ψ.map Ltilde'` in `Z` is an equivalence, proved by meet-cofinality and the diagonal criterion for
`(-1)`-truncatedness. -/
private theorem isIso_coveringSieveComparison
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (φ : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
         letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
         FrameHom (Opens X) (SubterminalClass Z))
    (Φobj : Opens X → SubterminalObject Z)
    (hΦ_mk : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
             ∀ U : Opens X, subterminalClassMk (Φobj U) = φ U)
    (Ltilde' : presheaves (nerve (OpensSmall X)) ⟶ Z)
    (Rtilde' : Z ⟶ presheaves (nerve (OpensSmall X)))
    (hAdjTilde' : IsQuasicategoryLeftAdjoint Ltilde' Rtilde')
    (hLexTilde' : IsLeftExact Ltilde')
    (hLtilde'_yon : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      ∀ u : OpensSmall X,
        Nonempty (HomotopyCategory.mk (Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex u))) ≅
          HomotopyCategory.mk (Φobj (opensSmallOrderIso X u)).val))
    (U : Opens X) (S : Set (Opens X)) (hS : IsCoveringSieve U S)
    (q_S_fun : Join (posetSubBelow (· ∈ S) U) (Discrete PUnit.{u + 2}) ⥤
      ULift.{u + 1} (OpensSmall X))
    (hq_S_fun_left : ∀ v : posetSubBelow (· ∈ S) U,
      q_S_fun.obj (Join.left v) = ULift.up ((opensSmallOrderIso X).symm v.1))
    (eULiftA : nerve (ULift.{u + 1} (OpensSmall X)) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OpensSmall X)))
    (heULiftA_zero : ∀ u : OpensSmall X,
      eULiftA.hom.app (op ⦋0⦌) (nerveVertex (ULift.up u)) = ULift.up (nerveVertex u))
    (q_S : simplicialJoin (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OpensSmall X)))
    (hq_S_inl : simplicialJoinInl (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ≫ q_S =
      nerveMap (Join.inclLeft (posetSubBelow (· ∈ S) U) (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
        eULiftA.hom)
    (hq_S_inr : simplicialJoinInr (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ≫ q_S =
      SSet.const (ULift.up (nerveVertex ((opensSmallOrderIso X).symm U))))
    (t : simplicialJoin (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ⟶
      presheaves (nerve (OpensSmall X)))
    (ψ : (presheaves (nerve (OpensSmall X))).Edge
      (SSet.yonedaEquiv (simplicialJoinInr (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ≫ t))
      (SSet.yonedaEquiv (simplicialJoinInr (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ≫
        q_S ≫ printedYonedaEmbedding (nerve (OpensSmall X)))))
    (ht_col : IsColimitDiagram t)
    (ht_base : simplicialJoinInl (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ≫ t =
      simplicialJoinInl (nerve (posetSubBelow (· ∈ S) U)) (Δ[0] : SSet.{u + 1}) ≫
        q_S ≫ printedYonedaEmbedding (nerve (OpensSmall X))) :
    letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
    IsIso (homMk (ψ.map Ltilde')) := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  let A := nerve (OpensSmall X)
  let : A.Quasicategory := (isNCategory_zero_nerve (OpensSmall X)).quasicategory
  let Ssub := posetSubBelow (· ∈ S) U
  let : Small.{u} (Opens X) := small_opens_local X
  let : Small.{u} Ssub := small_of_injective (f := fun v : Ssub ↦ v.1) Subtype.val_injective
  let K : SSet.{u + 1} := nerve Ssub
  have hSmallK : FunctorToTypes.Small.{u} K := fun n ↦ by
    change Small.{u} (ComposableArrows Ssub n.unop.len)
    refine small_of_injective (f := fun c : ComposableArrows Ssub n.unop.len ↦ fun i ↦ c.obj i) ?_
    intro c₁ c₂ hEq
    exact ComposableArrows.ext (fun i ↦ congrFun hEq i) (fun _ _ ↦ Subsingleton.elim _ _)
  let : FunctorToTypes.Small.{u} K := hSmallK
  let c : simplicialRightCone K ⟶ Z := t ≫ Ltilde'
  have hc : IsColimitDiagram c := hAdjTilde'.isColimitDiagram_comp t ht_col
  let W : Z _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  have hBaseC : simplicialRightConeDiagram.app K ≫ c =
      nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
        eULiftA.hom ≫ printedYonedaEmbedding A ≫ Ltilde' := by
    change simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ t ≫ Ltilde' = _
    rw [← Category.assoc, ht_base, ← Category.assoc (simplicialJoinInl K (Δ[0] : SSet.{u + 1})),
      hq_S_inl]
    dsimp only [Ssub, A]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _))
  have hc_val (v : Ssub) :
      (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveVertex v) =
        Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex ((opensSmallOrderIso X).symm v.1))) := by
    rw [hBaseC]
    have hFun : (nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun)).app (op ⦋0⦌)
        (nerveVertex v) = nerveVertex (ULift.up ((opensSmallOrderIso X).symm v.1)) :=
      ComposableArrows.ext₀ (hq_S_fun_left v)
    change (Ltilde'.app (op ⦋0⦌)) ((printedYonedaEmbedding A).app (op ⦋0⦌)
      (eULiftA.hom.app (op ⦋0⦌)
        ((nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun)).app (op ⦋0⦌)
          (nerveVertex v)))) = _
    rw [hFun, heULiftA_zero]
  -- Binary product family on `Z`.
  let b := binaryProductFamily hZ.exists_isLimitDiagram_binaryProduct
  let hb := isBinaryProductFamily_binaryProductFamily hZ.exists_isLimitDiagram_binaryProduct
  let prodApex : Z ⊗ Z ⟶ Z :=
    b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) Z
  have hSep := hZ.binaryProductPreservesColimitsSeparately (K := K) hb
  have hColZ : ∀ d : K ⟶ Z, ∃ c' : simplicialRightCone K ⟶ Z,
      simplicialRightConeDiagram.app K ≫ c' = d ∧ IsColimitDiagram c' := fun d ↦
    admitsSmallColimitsOfSize_of_isInfinityTopos hZ K d
  -- Step 5a: For each `v₀ : Ssub`, `prodApex(W, c(v₀)) ⟶ c(v₀)` (second projection) is an iso!
  let eSndEdge : (Δ[1] : SSet.{u + 1}) ⟶ simplicialLeftCone binaryProductShape.{u + 1} :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}))
  let sndCyl : (Z ⊗ Z) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Z :=
    (β_ (Z ⊗ Z) (Δ[1] : SSet.{u + 1})).hom ≫
      uncurry (b ≫ (pre eSndEdge).app Z)
  have heSnd0 : eSndEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      simplicialLeftConeVertex binaryProductShape.{u + 1} := by
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
        stdSimplex.δ 1 := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
        ext i; fin_cases i; rfl
      exact (congrArg SSet.stdSimplex.map h).trans (simplicialJoinStdIso_inl.{u + 1} 0 0).symm
    rw [← SSet.yonedaEquiv_const (eSndEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)),
      ← SSet.const_comp, hδ]
    have hComp : stdSimplex.δ (1 : Fin 2) ≫ eSndEdge =
        simplicialLeftConePoint.app binaryProductShape.{u + 1} := by
      change (stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1})) = _
      rw [h1]
      exact (simplicialJoinInl_naturality (𝟙 _) _).trans (Category.id_comp _)
    rw [hComp]; rfl
  have heSnd1 : eSndEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      binaryProductFoot true := by
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
        stdSimplex.δ 0 := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
        ext i; fin_cases i; rfl
      exact (congrArg SSet.stdSimplex.map h).trans (simplicialJoinStdIso_inr.{u + 1} 0 0).symm
    rw [← SSet.yonedaEquiv_const (eSndEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
      ← SSet.const_comp, hδ]
    have hComp : stdSimplex.δ (0 : Fin 2) ≫ eSndEdge =
        (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{u + 1} := by
      change (stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1})) = _
      rw [h0]
      exact simplicialJoinInr_naturality (𝟙 _) _
    rw [hComp]; rfl
  have hsndCyl0 : SSet.ι₀ ≫ sndCyl = prodApex := by
    dsimp only [sndCyl, prodApex]
    have hβ : SSet.ι₀ ≫ (β_ (Z ⊗ Z) (Δ[1] : SSet.{u + 1})).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Z ⊗ Z)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, braiding_hom_fst, lift_fst]; exact SSet.ι₀_snd _
      · rw [Category.assoc, braiding_hom_snd, lift_snd]; exact SSet.ι₀_fst _
    rw [← Category.assoc, hβ, ← comp_evalAtVertex, Category.assoc, evalAtVertex_pre_local, heSnd0]
  have hsndCyl1 : SSet.ι₁ ≫ sndCyl = snd Z Z := by
    dsimp only [sndCyl]
    have hβ : SSet.ι₁ ≫ (β_ (Z ⊗ Z) (Δ[1] : SSet.{u + 1})).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Z ⊗ Z)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, braiding_hom_fst, lift_fst]; exact SSet.ι₁_snd _
      · rw [Category.assoc, braiding_hom_snd, lift_snd]; exact SSet.ι₁_fst _
    rw [← Category.assoc, hβ, ← comp_evalAtVertex, Category.assoc, evalAtVertex_pre_local,
      heSnd1, hb.snd_eq]
  have hsndCyl_edge (p : (Z ⊗ Z) _⦋0⦌) :
      SSet.yonedaEquiv (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sndCyl) =
        (limitConeLeg (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) p))
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).edge := by
    rw [limitConeLeg_edge]
    dsimp only [sndCyl, eSndEdge]
    have hβ : lift (SSet.const p) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (β_ (Z ⊗ Z) (Δ[1] : SSet.{u + 1})).hom =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const p) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst]
      · rw [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
    rw [← Category.assoc, hβ, uncurry_natural_left, uncurry_pre]
    have hConst : (SSet.const ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶
        binaryProductShape.{u + 1}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
        (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) = coprod.inr := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      exact congrArg ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _).symm)
    rw [hConst]
    congr 1
    let leg1 : (Δ[1] : SSet.{u + 1}) ⟶ simplicialLeftCone binaryProductShape.{u + 1} :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr)
    have hStep : (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const p) ≫ ((Δ[1] : SSet.{u + 1}) ◁ b)) ≫
        (leg1 ▷ ((ihom (simplicialLeftCone binaryProductShape.{u + 1})).obj Z)) =
        leg1 ≫ lift (𝟙 (simplicialLeftCone binaryProductShape.{u + 1})) (SSet.const p) ≫
          (simplicialLeftCone binaryProductShape.{u + 1} ◁ b) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, lift_fst_assoc,
          Category.id_comp, Category.assoc, Category.assoc, whiskerLeft_fst, lift_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, whiskerRight_snd, whiskerLeft_snd, lift_snd_assoc,
          Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
          ← Category.assoc leg1 (SSet.const p), SSet.comp_const]
    change ((lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const p) ≫ ((Δ[1] : SSet.{u + 1}) ◁ b)) ≫
      (leg1 ▷ ((ihom (simplicialLeftCone binaryProductShape.{u + 1})).obj Z))) ≫
      (ihom.ev (simplicialLeftCone binaryProductShape.{u + 1})).app Z =
      leg1 ≫ functorSimplicialSetVertexEquiv (simplicialLeftCone binaryProductShape.{u + 1}) Z
        (b.app (op ⦋0⦌) p)
    rw [hStep, Category.assoc, Category.assoc]
    congr 1
    have hUnc : lift (𝟙 (simplicialLeftCone binaryProductShape.{u + 1})) (SSet.const p) ≫
        (simplicialLeftCone binaryProductShape.{u + 1} ◁ b) ≫
        (ihom.ev (simplicialLeftCone binaryProductShape.{u + 1})).app Z =
        functorSimplicialSetVertexEquiv (simplicialLeftCone binaryProductShape.{u + 1}) Z
          (b.app (op ⦋0⦌) p) := by
      symm
      refine functorSimplicialSetVertexEquiv_eq_of_const_uncurry (b.app (op ⦋0⦌) p) _ ?_
      have hB : SSet.const (b.app (op ⦋0⦌) p) = (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ Z ⊗ Z) ≫ b :=
        (SSet.const_comp p b).symm
      rw [hB, uncurry_natural_left]
      have hL : (simplicialLeftCone binaryProductShape.{u + 1}) ◁ SSet.const p =
          fst _ (Δ[0] : SSet.{u + 1}) ≫ lift (𝟙 _) (SSet.const p) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
        · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]
      rw [hL, Category.assoc]
      rfl
    exact hUnc
  have hSndIso (v₀ : Ssub) :=
    isIso_snd_coveringSieve_vertex hZ Φobj Ltilde' hLexTilde' hLtilde'_yon U S hS
      q_S_fun hq_S_fun_left eULiftA heULiftA_zero c hc hBaseC hc_val b hb hSep hColZ v₀
  -- Step 5b: Apply `isIso_apex_of_pointwise_isIso_colimitDiagrams` to `c ≫ (W × -)` → `c`!
  let Q_W : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Z :=
    (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const W) c ▷ (Δ[1] : SSet.{u + 1})) ≫ sndCyl
  have hQ_W0 : SSet.ι₀ ≫ Q_W =
      c ≫ lift (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const W) (𝟙 Z) ≫ prodApex := by
    dsimp only [Q_W]
    have hι₀ : SSet.ι₀ ≫ (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const W) c ▷
        (Δ[1] : SSet.{u + 1})) =
        lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const W) c ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀_fst]
      · simp [SSet.ι₀_snd]
    rw [← Category.assoc, hι₀, Category.assoc, hsndCyl0, ← Category.assoc]
    have hL : lift (stdSimplex.isTerminalObj₀.from (simplicialRightCone K) ≫ SSet.const W) c =
        c ≫ lift (stdSimplex.isTerminalObj₀.from Z ≫ SSet.const W) (𝟙 Z) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc, SSet.comp_const, SSet.comp_const]
      · rw [lift_snd, Category.assoc, lift_snd, Category.comp_id]
    exact congrArg (· ≫ prodApex) hL
  have hQ_W1 : SSet.ι₁ ≫ Q_W = c := by
    dsimp only [Q_W]
    have hι₁ : SSet.ι₁ ≫ (lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const W) c ▷
        (Δ[1] : SSet.{u + 1})) =
        lift (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const W) c ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁_fst]
      · simp [SSet.ι₁_snd]
    rw [← Category.assoc, hι₁, Category.assoc, hsndCyl1, lift_snd]
  have hQ_W_vert (x : (simplicialRightCone K) _⦋0⦌) :
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Q_W =
        lift (SSet.const ((W, c.app (op ⦋0⦌) x) : (Z ⊗ Z) _⦋0⦌)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sndCyl := by
    dsimp only [Q_W]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, SSet.comp_const]
        exact (SSet.const_comp ((W, c.app (op ⦋0⦌) x) : (Z ⊗ Z) _⦋0⦌) (fst Z Z)).symm
      · rw [Category.assoc, lift_snd, SSet.const_comp]
        exact (SSet.const_comp ((W, c.app (op ⦋0⦌) x) : (Z ⊗ Z) _⦋0⦌) (snd Z Z)).symm
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have hQ_Wpt : ∀ k : K _⦋0⦌,
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)) (𝟙 Δ[1]) ≫ Q_W)))) := by
    intro k
    obtain ⟨v₀, rfl⟩ : ∃ v₀ : Ssub, nerveVertex v₀ = k := ⟨k.obj 0, ComposableArrows.ext₀ rfl⟩
    let pWv₀ : (Z ⊗ Z) _⦋0⦌ :=
      (W, (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveVertex v₀))
    have hEdgeEq : (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) (nerveVertex v₀)))
          (𝟙 Δ[1]) ≫ Q_W))).edge =
        (limitConeLeg (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pWv₀))
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).edge := by
      dsimp only [Edge.mk'_edge]
      rw [hQ_W_vert]
      exact hsndCyl_edge pWv₀
    exact isIso_homMk_of_edge_eq _ _ hEdgeEq.symm (hSndIso v₀)
  let pWW : (Z ⊗ Z) _⦋0⦌ := (W, W)
  have hSndWW : IsIso (homMk (limitConeLeg (functorSimplicialSetVertexEquiv _ Z
      (b.app (op ⦋0⦌) pWW))
      ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)))) := by
    have hApIso := isIso_apex_of_pointwise_isIso_colimitDiagrams hColZ Q_W
      (hQ_W0.symm ▸ hSep.2 (SSet.const W) c hc) (hQ_W1.symm ▸ hc) hQ_Wpt
    have hEdgeEq : (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ Q_W))).edge =
        (limitConeLeg (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pWW))
          ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).edge := by
      dsimp only [Edge.mk'_edge]
      rw [hQ_W_vert]
      have hCW : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = W :=
        (SSet.yonedaEquiv_comp _ c).symm
      rw [hCW]
      exact hsndCyl_edge pWW
    exact isIso_homMk_of_edge_eq _ _ hEdgeEq hApIso
  -- Step 5c: Hence `W` is `(-1)`-truncated!
  have hW_trunc : IsTruncatedObject (-1) W :=
    isTruncatedObject_neg_one_of_isIso_snd_binaryProduct _ (hb.isLimit pWW)
      (by
        have h1 := congrArg (fun m : Z ⊗ Z ⟶ Z ↦ m.app (op ⦋0⦌) pWW) hb.fst_eq
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        have hEv : SSet.yonedaEquiv ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
            simplicialLeftConeDiagram.app binaryProductShape ≫
            functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pWW)) =
            (evalAtVertex (binaryProductFoot false) Z).app (op ⦋0⦌) (b.app (op ⦋0⦌) pWW) := by
          have hP : b.app (op ⦋0⦌) pWW = functionSpaceVertexEquiv _ Z
              (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pWW)) :=
            (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv _ Z) _).symm.trans
              (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ Z _)
          rw [hP, evalAtVertex_app_functionSpaceVertexEquiv]
          exact SSet.yonedaEquiv_comp _ _
        exact hEv.trans h1)
      (by
        have h2 := congrArg (fun m : Z ⊗ Z ⟶ Z ↦ m.app (op ⦋0⦌) pWW) hb.snd_eq
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        have hEv : SSet.yonedaEquiv ((coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
            simplicialLeftConeDiagram.app binaryProductShape ≫
            functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pWW)) =
            (evalAtVertex (binaryProductFoot true) Z).app (op ⦋0⦌) (b.app (op ⦋0⦌) pWW) := by
          have hP : b.app (op ⦋0⦌) pWW = functionSpaceVertexEquiv _ Z
              (functorSimplicialSetVertexEquiv _ Z (b.app (op ⦋0⦌) pWW)) :=
            (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv _ Z) _).symm.trans
              (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ Z _)
          rw [hP, evalAtVertex_app_functionSpaceVertexEquiv]
          exact SSet.yonedaEquiv_comp _ _
        exact hEv.trans h2)
      hSndWW
  -- Step 5d: Compare `[W]` and `[Ltilde' (y_U)] = φ U` in `SubterminalClass Z`!
  let yU_vert := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q_S ≫ printedYonedaEmbedding A)
  have hTarget_eq : yU_vert = printedYonedaVertex (nerveVertex ((opensSmallOrderIso X).symm U)) := by
    dsimp only [yU_vert]
    have h1 : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q_S ≫ printedYonedaEmbedding A =
        SSet.const (printedYonedaVertex (nerveVertex ((opensSmallOrderIso X).symm U))) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ printedYonedaEmbedding A) hq_S_inr)).trans
        (SSet.const_comp _ _)
    rw [h1, SSet.yonedaEquiv_const]
  obtain ⟨isoU⟩ := hLtilde'_yon ((opensSmallOrderIso X).symm U)
  have hLU_trunc : IsTruncatedObject (-1) (Ltilde'.app (op ⦋0⦌) yU_vert) := by
    rw [hTarget_eq]
    exact (isTruncatedObject_iff_of_iso isoU (-1)).2 (Φobj _).property
  have hW_eq_LU : subterminalClassMk ⟨W, hW_trunc⟩ =
      subterminalClassMk ⟨Ltilde'.app (op ⦋0⦌) yU_vert, hLU_trunc⟩ := by
    apply le_antisymm
    · have hWeq : Ltilde'.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ t)) = W :=
        (SSet.yonedaEquiv_comp _ Ltilde').symm
      exact (subterminalClassMk_le_iff _ _).2 ⟨(ψ.map Ltilde').ofEq hWeq rfl⟩
    · have hU_class : subterminalClassMk ⟨Ltilde'.app (op ⦋0⦌) yU_vert, hLU_trunc⟩ = φ U := by
        have h1 : subterminalClassMk ⟨Ltilde'.app (op ⦋0⦌) yU_vert, hLU_trunc⟩ =
            subterminalClassMk (Φobj (opensSmallOrderIso X ((opensSmallOrderIso X).symm U))) := by
          rw [subterminalClassMk_eq_iff]
          exact ⟨eqToIso (congrArg HomotopyCategory.mk (congrArg (Ltilde'.app (op ⦋0⦌)) hTarget_eq)) ≪≫ isoU⟩
        rw [h1, hΦ_mk, (opensSmallOrderIso X).apply_symm_apply]
      have hSup : sSup S = U := le_antisymm (sSup_le hS.2.1) fun x hx ↦ by
        obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
        exact Opens.mem_sSup.2 ⟨V, hVS, hxV⟩
      rw [hU_class, ← hSup, map_sSup, sSup_image]
      refine (subterminalClassFrame_le_iff hZ _ _).1 (iSup₂_le ?_)
      intro V hVS
      refine (subterminalClassFrame_le_iff hZ _ _).2 ?_
      have hVU : V ≤ U := hS.2.1 V hVS
      let vS : Ssub := ⟨V, hVU, hVS⟩
      obtain ⟨isoV⟩ := hLtilde'_yon ((opensSmallOrderIso X).symm V)
      have hV_eq : φ V = subterminalClassMk ⟨(simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌)
          (nerveVertex vS), by
            rw [hc_val vS]
            exact (isTruncatedObject_iff_of_iso isoV (-1)).2 (Φobj _).property⟩ := by
        have h1 : subterminalClassMk (Φobj (opensSmallOrderIso X ((opensSmallOrderIso X).symm V))) =
            subterminalClassMk ⟨Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex
              ((opensSmallOrderIso X).symm V))),
              (isTruncatedObject_iff_of_iso isoV (-1)).2 (Φobj _).property⟩ :=
          (subterminalClassMk_eq_iff _ _).2 ⟨isoV.symm⟩
        have h2 : subterminalClassMk (Φobj V) =
            subterminalClassMk (Φobj (opensSmallOrderIso X ((opensSmallOrderIso X).symm V))) := by
          rw [(opensSmallOrderIso X).apply_symm_apply V]
        have h3 : subterminalClassMk ⟨Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex
              ((opensSmallOrderIso X).symm V))),
              (isTruncatedObject_iff_of_iso isoV (-1)).2 (Φobj _).property⟩ =
            subterminalClassMk ⟨(simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌)
              (nerveVertex vS), by
                rw [hc_val vS]
                exact (isTruncatedObject_iff_of_iso isoV (-1)).2 (Φobj _).property⟩ :=
          (subterminalClassMk_eq_iff _ _).2 ⟨eqToIso (congrArg HomotopyCategory.mk (hc_val vS).symm)⟩
        exact (hΦ_mk V).symm.trans (h2.trans (h1.trans h3))
      rw [hV_eq, subterminalClassMk_le_iff]
      exact ⟨joinConeLeg c (nerveVertex vS)⟩
  obtain ⟨isoWL⟩ := (subterminalClassMk_eq_iff _ _).1 hW_eq_LU
  have hWeq : Ltilde'.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ t)) = W :=
    (SSet.yonedaEquiv_comp _ Ltilde').symm
  have hSubHom : Subsingleton (HomotopyCategory.mk W ⟶
      HomotopyCategory.mk (Ltilde'.app (op ⦋0⦌) yU_vert)) := by
    have htr := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1)
      W (Ltilde'.app (op ⦋0⦌) yU_vert)).1 (hLU_trunc W)
    exact ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv _ _).symm.trans
      (realizationComponentEquiv _)).subsingleton_congr.mpr (htr.1 (by decide))
  have hIsoOfEq : IsIso (homMk ((ψ.map Ltilde').ofEq hWeq rfl)) := by
    have hEqHom : homMk ((ψ.map Ltilde').ofEq hWeq rfl) = isoWL.hom :=
      hSubHom.elim _ _
    rw [hEqHom]
    exact Iso.isIso_hom isoWL
  exact isIso_homMk_of_edge_eq ((ψ.map Ltilde').ofEq hWeq rfl) (ψ.map Ltilde') rfl hIsoOfEq

set_option maxHeartbeats 600000 in
/-- Step 4.4b: Every `Rtilde z` is a sheaf on `X`, proved by transporting
`isIso_coveringSieveComparison` via `SmallSetLocality` and `PresheafConeComparison`. -/
private theorem isSheaf_of_leftExact_presheafExtension
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (φ : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
         letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
         FrameHom (Opens X) (SubterminalClass Z))
    (Φobj : Opens X → SubterminalObject Z)
    (hΦ_mk : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
             ∀ U : Opens X, subterminalClassMk (Φobj U) = φ U)
    (Ltilde : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶ Z)
    (Rtilde : Z ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u})
    (hAdjTilde : IsQuasicategoryLeftAdjoint Ltilde Rtilde)
    (hLexTilde : IsLeftExact Ltilde)
    (hLtilde_open : ∀ U : Opens X,
      Nonempty (HomotopyCategory.mk
        (Ltilde.app (op ⦋0⦌) ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) (openSubterminal U))) ≅
        HomotopyCategory.mk (Φobj U).val)) :
    Subcomplex.range Rtilde ≤ sheavesOfSpace X spaces.{u} := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  let : Small.{u} (Opens X) := small_opens_local X
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let A := nerve (OpensSmall X)
  let : A.Quasicategory := (isNCategory_zero_nerve (OpensSmall X)).quasicategory
  let ePre : presheaves A ≅ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} :=
    preIso (nerveOpOpensIso X) spaces.{u}
  let Ltilde' : presheaves A ⟶ Z := ePre.hom ≫ Ltilde
  let Rtilde' : Z ⟶ presheaves A := Rtilde ≫ ePre.inv
  have hAdjTilde' : IsQuasicategoryLeftAdjoint Ltilde' Rtilde' :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso ePre) hAdjTilde
  have hLexTilde' : IsLeftExact Ltilde' := (isLeftExact_of_isIso ePre.hom).comp hLexTilde
  have hLtilde'_yon (u : OpensSmall X) :
      Nonempty (HomotopyCategory.mk (Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex u))) ≅
        HomotopyCategory.mk (Φobj (opensSmallOrderIso X u)).val) := by
    obtain ⟨isoY⟩ := opensYoneda_iso_openSubterminal X (nerveVertex u)
    obtain ⟨isoO⟩ := hLtilde_open (opensSmallOrderIso X u)
    have hMapY : (opensPresheavesIso X).hom.app (op ⦋0⦌)
        ((PresheafAmbient.yoneda.{u, u + 1} A).app (op ⦋0⦌) (ULift.up (ULift.up (nerveVertex u)))) =
        ePre.hom.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex u)) :=
      opensPresheavesIso_hom_yoneda X u
    have hSrcEq : Ltilde'.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex u)) =
        Ltilde.app (op ⦋0⦌) (ePre.hom.app (op ⦋0⦌) (printedYonedaVertex (nerveVertex u))) := rfl
    exact ⟨mapHomotopyCategory_iso_transport Ltilde hSrcEq rfl
      (eqToIso (congrArg HomotopyCategory.mk hMapY.symm) ≪≫ isoY) ≪≫ isoO⟩
  apply range_le_fullSubcategory_of_vertices
  intro z
  change IsSheaf ((functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm
    (Rtilde.app (op ⦋0⦌) z))
  intro U S hS
  let Ssub := posetSubBelow (· ∈ S) U
  let : Small.{u} Ssub := small_of_injective (f := fun v : Ssub ↦ v.1) Subtype.val_injective
  let K : SSet.{u + 1} := nerve Ssub
  have hSmallK : FunctorToTypes.Small.{u} K := fun n ↦ by
    change Small.{u} (ComposableArrows Ssub n.unop.len)
    refine small_of_injective (f := fun c : ComposableArrows Ssub n.unop.len ↦ fun i ↦ c.obj i) ?_
    intro c₁ c₂ hEq
    exact ComposableArrows.ext (fun i ↦ congrFun hEq i) (fun _ _ ↦ Subsingleton.elim _ _)
  let : FunctorToTypes.Small.{u} K := hSmallK
  let q_S_fun : Join Ssub (Discrete PUnit.{u + 2}) ⥤ ULift.{u + 1} (OpensSmall X) :=
    { obj := fun x ↦ match x with
        | Join.left v => ULift.up ((opensSmallOrderIso X).symm v.1)
        | Join.right _ => ULift.up ((opensSmallOrderIso X).symm U)
      map := fun {x y} f ↦ by
        cases x with
        | left v =>
          cases y with
          | left w =>
            have hle : v.1 ≤ w.1 := leOfHom f.down
            exact homOfLE (ULift.up_le.2 ((opensSmallOrderIso X).symm.monotone hle))
          | right _ =>
            exact homOfLE (ULift.up_le.2 ((opensSmallOrderIso X).symm.monotone v.2.1))
        | right _ =>
          cases y with
          | left _ => exact f.elim
          | right _ => exact 𝟙 _
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let eULiftA : nerve (ULift.{u + 1} (OpensSmall X)) ≅ (SSet.uliftFunctor.{u + 1, u}).obj A :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun c ↦ ULift.up
          { obj := fun i ↦ (c.obj i).down
            map := fun f ↦ homOfLE (ULift.up_le.1 (leOfHom (c.map f)))
            map_id := fun _ ↦ Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        invFun := fun c ↦
          { obj := fun i ↦ ULift.up (c.down.obj i)
            map := fun f ↦ homOfLE (ULift.up_le.2 (leOfHom (c.down.map f)))
            map_id := fun _ ↦ Subsingleton.elim _ _
            map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
        left_inv := fun _ ↦ ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun _ ↦ ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)) })
      (fun _ ↦ by ext _; rfl)
  let eJoinS : simplicialJoinBifunctor.obj (K, nerve (Discrete PUnit.{u + 2})) ≅
      nerve (Join Ssub (Discrete PUnit.{u + 2})) :=
    (LeanFormalizations.Quasicategories.nerveJoinIso Ssub (Discrete PUnit.{u + 2})).symm
  let q_S : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom) ≫
      eJoinS.hom ≫ nerveMap q_S_fun ≫ eULiftA.hom
  have hq_S_inl : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ q_S =
      nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫ eULiftA.hom := by
    dsimp only [q_S]
    have hStep : (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom)) ≫ eJoinS.hom =
        nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2})) := by
      rw [simplicialJoinInl_naturality, Category.id_comp]
      exact LeanFormalizations.Quasicategories.nerveJoinIso_inl Ssub (Discrete PUnit.{u + 2})
    calc simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom) ≫
          eJoinS.hom ≫ nerveMap q_S_fun ≫ eULiftA.hom
        = ((simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom)) ≫ eJoinS.hom) ≫
            nerveMap q_S_fun ≫ eULiftA.hom := by simp only [Category.assoc]
      _ = (nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2})) ≫ nerveMap q_S_fun) ≫ eULiftA.hom := by
          rw [hStep, Category.assoc]
      _ = nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫ eULiftA.hom := by
          rw [← nerveMap_comp]
  have hq_S_inr : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q_S =
      SSet.const (ULift.up (nerveVertex ((opensSmallOrderIso X).symm U))) := by
    dsimp only [q_S]
    have hStep : (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom)) ≫ eJoinS.hom =
        stdZeroIsoNervePUnit.hom ≫ nerveMap (Join.inclRight Ssub (Discrete PUnit.{u + 2})) := by
      rw [simplicialJoinInr_naturality, Category.assoc]
      exact congrArg (stdZeroIsoNervePUnit.hom ≫ ·)
        (LeanFormalizations.Quasicategories.nerveJoinIso_inr Ssub (Discrete PUnit.{u + 2}))
    have hAll : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom) ≫
        eJoinS.hom ≫ nerveMap q_S_fun ≫ eULiftA.hom =
        stdZeroIsoNervePUnit.hom ≫ nerveMap (Join.inclRight Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
          eULiftA.hom := by
      calc simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom) ≫
            eJoinS.hom ≫ nerveMap q_S_fun ≫ eULiftA.hom
          = ((simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map (𝟙 K ×ₘ stdZeroIsoNervePUnit.hom)) ≫ eJoinS.hom) ≫
              nerveMap q_S_fun ≫ eULiftA.hom := by simp only [Category.assoc]
        _ = stdZeroIsoNervePUnit.hom ≫
              (nerveMap (Join.inclRight Ssub (Discrete PUnit.{u + 2})) ≫ nerveMap q_S_fun) ≫
              eULiftA.hom := by rw [hStep, Category.assoc, Category.assoc]
        _ = stdZeroIsoNervePUnit.hom ≫
              nerveMap (Join.inclRight Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫
              eULiftA.hom := by rw [← nerveMap_comp]
    refine hAll.trans ?_
    apply SSet.yonedaEquiv.injective
    have hRHS := SSet.yonedaEquiv_const (X := (SSet.uliftFunctor.{u + 1, u}).obj A)
      (ULift.up (nerveVertex ((opensSmallOrderIso X).symm U)))
    exact (ULift.ext (ComposableArrows.ext₀ rfl)).trans hRHS.symm
  let eKOp : nerve Ssubᵒᵖ ≅ K.op := nerveOpIso Ssub
  let loc : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u + 1}), K.op) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj A.op := liftedOppositeCone q_S
  have hConeMatch : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
      loc ≫ (nerveOpOpensIso X).hom = posetCone (· ∈ S) U := by
    apply eq_of_app_zero_eq_nerve_op_poset
    intro y
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) y with
      ⟨t, rfl⟩ | ⟨v, rfl⟩
    · have ht : t = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst ht
      have h0Id : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u + 1}) _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      have hR : (posetCone (· ∈ S) U).app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = posetOpVertex U := by
        have h := congrArg SSet.yonedaEquiv (posetCone_inl (· ∈ S) U)
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
        change (posetCone (· ∈ S) U).app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ)).app (op ⦋0⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = posetOpVertex U at h
        rwa [h0Id] at h
      have hL : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
          loc ≫ (nerveOpOpensIso X).hom) =
          SSet.const (posetOpVertex U) := by
        have h1 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op :=
          (simplicialJoinInl_naturality (𝟙 _) eKOp.hom).trans (Category.id_comp _)
        let eOpp : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u + 1}), K.op) ≅
            (simplicialJoin K (Δ[0] : SSet.{u + 1})).op :=
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).symm
        have hFree : simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫ eOpp.hom =
            (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
              SSet.opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u + 1})) := by
          apply (cancel_mono eOpp.inv).1
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
          have hfr := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free K ⦋0⦌
          change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op =
            (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
              (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u + 1})) ≫
                (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌).hom)
          rw [hfr, Iso.inv_hom_id_assoc]
        have h2 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫ loc =
            (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInr K Δ[0] ≫ q_S) ≫
              (liftedOppositeIso A).inv := by
          change simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫
            (eOpp.hom ≫ SSet.opFunctor.map q_S) ≫ (liftedOppositeIso A).inv = _
          rw [← Category.assoc, ← Category.assoc, hFree, Category.assoc, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map _), ← Functor.map_comp]
        calc simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
              loc ≫ (nerveOpOpensIso X).hom
            = (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫ loc) ≫
                (nerveOpOpensIso X).hom := by
              rw [← Category.assoc, h1, ← Category.assoc (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op)]
          _ = ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
                SSet.opFunctor.map (SSet.const (ULift.up (nerveVertex ((opensSmallOrderIso X).symm U)))) ≫
                (liftedOppositeIso A).inv) ≫ (nerveOpOpensIso X).hom := by
              rw [h2, hq_S_inr]
          _ = SSet.const (posetOpVertex U) := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              have h0 : SSet.yonedaEquiv ((SSet.stdSimplex.opIso ⦋0⦌).inv ≫
                  SSet.opFunctor.map (SSet.const (ULift.up (nerveVertex ((opensSmallOrderIso X).symm U)))) ≫
                  (liftedOppositeIso A).inv) =
                  ULift.up (SSet.opObjEquiv.symm (nerveVertex ((opensSmallOrderIso X).symm U))) := rfl
              rw [SSet.yonedaEquiv_comp, h0, nerveOpOpensIso_hom_app_zero,
                (opensSmallOrderIso X).apply_symm_apply]
      rw [hR]
      have hL0 := congrArg SSet.yonedaEquiv hL
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hL0
      change (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
        loc ≫ (nerveOpOpensIso X).hom).app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ)).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = posetOpVertex U at hL0
      rwa [h0Id] at hL0
    · obtain ⟨v, rfl⟩ : ∃ w : Ssub, posetOpVertex w = v :=
        ⟨(v.obj 0).unop, ComposableArrows.ext₀ rfl⟩
      have hR : (posetCone (· ∈ S) U).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ)).app (op ⦋0⦌)
            (posetOpVertex v)) = posetOpVertex v.1 :=
        ConcreteCategory.congr_hom (congr_app (posetCone_inr (· ∈ S) U) (op ⦋0⦌)) (posetOpVertex v)
      have hL : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
          loc ≫ (nerveOpOpensIso X).hom).app (op ⦋0⦌) (posetOpVertex v) =
          posetOpVertex v.1 := by
        have h1 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) =
            eKOp.hom ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op :=
          simplicialJoinInr_naturality (𝟙 _) eKOp.hom
        have h2 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op ≫ loc =
            SSet.opFunctor.map (simplicialJoinInl K Δ[0] ≫ q_S) ≫ (liftedOppositeIso A).inv := by
          dsimp only [loc, liftedOppositeCone]
          have hRes : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram q_S =
              SSet.opFunctor.map (simplicialRightConeDiagram.app K ≫ q_S) :=
            oppositeCoconeDiagram_restrict q_S
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (liftedOppositeIso A).inv) hRes)
        have hAll : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
            loc ≫ (nerveOpOpensIso X).hom =
            (eKOp.hom ≫ SSet.opFunctor.map (simplicialJoinInl K Δ[0] ≫ q_S) ≫
              (liftedOppositeIso A).inv) ≫ (nerveOpOpensIso X).hom := by
          calc simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve Ssubᵒᵖ) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
                loc ≫ (nerveOpOpensIso X).hom
              = eKOp.hom ≫ (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op ≫ loc) ≫
                  (nerveOpOpensIso X).hom := by
                rw [← Category.assoc, h1, Category.assoc,
                  ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op)]
            _ = (eKOp.hom ≫ SSet.opFunctor.map (simplicialJoinInl K Δ[0] ≫ q_S) ≫
                  (liftedOppositeIso A).inv) ≫ (nerveOpOpensIso X).hom := by
                rw [h2]; simp only [Category.assoc]
        rw [hAll, hq_S_inl]
        have h0 : ((eKOp.hom ≫ SSet.opFunctor.map
            (nerveMap (Join.inclLeft Ssub (Discrete PUnit.{u + 2}) ⋙ q_S_fun) ≫ eULiftA.hom) ≫
            (liftedOppositeIso A).inv).app (op ⦋0⦌)) (posetOpVertex v) =
            ULift.up (SSet.opObjEquiv.symm (nerveVertex ((opensSmallOrderIso X).symm v.1))) := rfl
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h0, nerveOpOpensIso_hom_app_zero,
          (opensSmallOrderIso X).apply_symm_apply]
      exact hL.trans hR.symm
  obtain ⟨t, ψ, ht_col, ht_base, _, hCrit⟩ := PresheafConeComparison.exists_colimitComparison q_S
  have hψ_iso : IsIso (homMk (ψ.map Ltilde')) :=
    isIso_coveringSieveComparison hZ φ Φobj hΦ_mk Ltilde' Rtilde' hAdjTilde' hLexTilde'
      hLtilde'_yon U S hS q_S_fun (fun _ ↦ rfl) eULiftA (fun _ ↦ rfl) q_S hq_S_inl hq_S_inr
      t ψ ht_col ht_base
  have hLocal : LocalEquivalences.IsLocal {SSet.yonedaEquiv.symm ψ.edge} (Rtilde'.app (op ⦋0⦌) z) := by
    refine (SmallSetLocality.isLocal_rightAdjoint_iff hAdjTilde' {SSet.yonedaEquiv.symm ψ.edge} z).2 ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [Set.mem_singleton_iff] at hf; subst hf
    change IsEquivalenceEdge (LocalEquivalences.representedEdge z
      (SSet.yonedaEquiv.symm ψ.edge ≫ Ltilde'))
    have hEdgeEq : SSet.yonedaEquiv.symm ψ.edge ≫ Ltilde' =
        SSet.yonedaEquiv.symm (ψ.map Ltilde').edge := by
      rw [SSet.yonedaEquiv_symm_comp]; rfl
    rw [hEdgeEq]
    have hEqv : IsEquivalenceEdge (SSet.yonedaEquiv.symm (ψ.map Ltilde').edge) := by
      change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ψ.map Ltilde').edge))))
      rw [Equiv.apply_symm_apply]
      exact isIso_homMk_of_edge_eq (ψ.map Ltilde') _ rfl hψ_iso
    exact isSEquivalence_of_isEquivalenceEdge ∅ hEqv z (fun _ h ↦ h.elim)
  have hNatIso : IsIso (LocalEquivalences.nativePrecomposition (C := presheaves A)
      (Rtilde'.app (op ⦋0⦌) z) (SSet.yonedaEquiv.symm ψ.edge)) :=
    (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge _ _).2
      (hLocal (SSet.yonedaEquiv.symm ψ.edge) rfl)
  let vR : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj A.op)).obj spaces.{u}) _⦋0⦌ :=
    Rtilde'.app (op ⦋0⦌) z
  have hLimOpp : IsLimitDiagram (loc ≫
      (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u}).symm vR) := by
    have h := (hCrit ((functionSpaceVertexEquiv _ spaces.{u}).symm vR)).2
    rw [Equiv.apply_symm_apply] at h
    exact h hNatIso
  have hEqDiag : (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u}).symm vR =
      (nerveOpOpensIso X).hom ≫ (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm
        (Rtilde.app (op ⦋0⦌) z) := by
    apply (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u}).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  rw [hEqDiag] at hLimOpp
  have hLimPre := (isLimitDiagram_precomp_iso_iff eKOp _).2 hLimOpp
  have hMatch : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
      loc ≫ (nerveOpOpensIso X).hom ≫
      (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm (Rtilde.app (op ⦋0⦌) z) =
      posetCone (· ∈ S) U ≫
      (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm (Rtilde.app (op ⦋0⦌) z) := by
    calc simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
          loc ≫ (nerveOpOpensIso X).hom ≫
          (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm (Rtilde.app (op ⦋0⦌) z)
        = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eKOp.hom) ≫
            loc ≫ (nerveOpOpensIso X).hom) ≫
          (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}).symm (Rtilde.app (op ⦋0⦌) z) := by
          simp only [Category.assoc]
      _ = _ := congrArg (· ≫ _) hConeMatch
  exact hMatch ▸ hLimPre

/-- **Frame-homomorphism surjectivity onto geometric morphisms `Z ⟶ Shv(X)` (HTT 6.4.5.7 for
spatial locales).** Every frame homomorphism `φ : Opens X →_Frm SubterminalClass Z` is realized
by a geometric morphism `p : Z ⟶ Shv(X)`. -/
theorem exists_geometricMorphism_of_frameHom
    {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (φ : letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
         letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
         FrameHom (Opens X) (SubterminalClass Z)) :
    ∃ p : GeometricMorphism.{u, u + 1} Z (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      letI : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
      letI : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
      geometricMorphismFrameHom hZ p = φ := by
  let : Z.Quasicategory := quasicategory_of_isInfinityTopos hZ
  let : Order.Frame (SubterminalClass Z) := subterminalClassFrame hZ
  let Shv := (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  let : Shv.Quasicategory := quasicategory_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace X)
  let Φobj (U : Opens X) : SubterminalObject Z := (Quotient.exists_rep (φ U)).choose
  have hΦ_mk (U : Opens X) : subterminalClassMk (Φobj U) = φ U :=
    (Quotient.exists_rep (φ U)).choose_spec
  obtain ⟨Ltilde, Rtilde, hAdjTilde, hLexTilde, hLtilde_open⟩ :=
    exists_leftExact_presheafExtension_of_frameHom hZ φ Φobj hΦ_mk
  have hRtilde_sheaf : Subcomplex.range Rtilde ≤ sheavesOfSpace X spaces.{u} :=
    isSheaf_of_leftExact_presheafExtension hZ φ Φobj hΦ_mk Ltilde Rtilde hAdjTilde hLexTilde
      hLtilde_open
  let R_φ : Z ⟶ Shv := Subcomplex.lift Rtilde hRtilde_sheaf
  let L_φ : Shv ⟶ Z := (sheavesOfSpace X spaces.{u}).ι ≫ Ltilde
  have hAdj_φ : IsQuasicategoryLeftAdjoint L_φ R_φ :=
    isQuasicategoryLeftAdjoint_lift_fullSubcategory (sheafObjects X spaces.{u}) R_φ (by
      simpa only [R_φ, Subcomplex.lift_ι] using hAdjTilde)
  have hLex_φ : IsLeftExact L_φ := by
    obtain ⟨a, ha, _⟩ := exists_leftAdjoint_sheavesOfSpace_ι X
    have hιLex : IsLeftExact (sheavesOfSpace X spaces.{u}).ι :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        (IsInfinityTopos.admitsFiniteColimits_op (isInfinityTopos_sheavesOfSpace X)) _).2
        fun _ _ q hq ↦ ha.isLimitDiagram_comp q hq
    exact hιLex.comp hLexTilde
  let p_φ : GeometricMorphism.{u, u + 1} Z Shv :=
    ⟨hZ, isInfinityTopos_sheavesOfSpace X, R_φ, L_φ, hAdj_φ, hLex_φ⟩
  refine ⟨p_φ, ?_⟩
  ext U
  exact (geometricMorphismFrameHom_apply hZ p_φ U).trans
    (((subterminalClassMk_eq_iff _ _).2 (hLtilde_open U)).trans (hΦ_mk U))

end CoveringSieveSheaf

end

end HigherToposTheory.LocallyCompactProductToposPullback
