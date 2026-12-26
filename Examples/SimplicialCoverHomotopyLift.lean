module

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.SimplicialCoverHomotopyLift

open CategoryTheory HigherToposTheory Opposite SSet
open scoped BigOperators MonoidalCategory Simplicial

noncomputable section

private abbrev G := Multiplicative ℤ

private def turn : Δ[1] ⟶ BG G :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (Multiplicative.ofAdd (1 : ℤ) :
      SingleObj.star G ⟶ SingleObj.star G))

private def vertex (i : Fin 2) : (Δ[1] : SSet) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private def endpoint (i : Fin 2) : Δ[0] ⟶ Δ[1] :=
  SSet.const (vertex i)

private def move : SSet.Homotopy (endpoint 0) (endpoint 1) where
  h := CartesianMonoidalCategory.snd _ _
  h₀ := SSet.ι₀_snd _
  h₁ := SSet.ι₁_snd _
  rel := by ext n ⟨⟨_, hx⟩, _⟩; exact False.elim hx

private def start : (Δ[0] : SSet) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)

/-- The endpoint transport along the labeled edge sends sheet zero to sheet minus one. -/
example :
    ((simplicialCover.homotopyIso (simplicialCover.homotopyPostcomp move turn)).hom.app
      (op ⦋0⦌) (start, 1)).2 = Multiplicative.ofAdd (-1) := by
  change 1 * (simplexOriginEdge turn (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 1)⁻¹ = _
  rw [one_mul]
  unfold simplexOriginEdge
  have h :
      turn.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        ComposableArrows.mk₁ (Multiplicative.ofAdd (1 : ℤ) :
          SingleObj.star G ⟶ SingleObj.star G) :=
    SSet.yonedaEquiv_symm_app_id _
  rw [h]
  rfl

private abbrev startCover := simplicialCover (endpoint 0 ≫ turn)
private abbrev intervalCover := simplicialCover turn
private abbrev integerCoefficients := AddCommGrpCat.of (ULift.{0} ℤ)

private def liftedVertex : startCover _⦋0⦌ := (start, 1)

private def liftedEdge : intervalCover _⦋1⦌ :=
  (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), 1)

/-- The degree-zero prism takes the basis vertex on sheet zero to minus the
basis edge beginning on that sheet, with the alternating-face sign. -/
example :
    (coverChainComplexMap_liftHomotopy turn move).hom 0 1
        (startCover.ιChainComplex (R := integerCoefficients) liftedVertex (ULift.up 1)) =
      -intervalCover.ιChainComplex (R := integerCoefficients) liftedEdge (ULift.up 1) := by
  let x : (coverChainComplex (endpoint 0 ≫ turn)).X 0 :=
    startCover.ιChainComplex (R := integerCoefficients) liftedVertex (ULift.up 1)
  refine (coverChainComplexMap_liftHomotopy_hom_apply turn move 0 1 x).trans ?_
  let K := (simplicialCover.liftHomotopy turn move).toSimplicialObjectHomotopy
  let F := Limits.sigmaConst.obj integerCoefficients
  have hK : K.h (0 : Fin 1) liftedVertex = liftedEdge := by
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k <;> rfl
    · rfl
  let s := startCover.ιChainComplex (R := integerCoefficients) liftedVertex
  have hs : s ≫ (SSet.Homotopy.chainComplexMap
      (simplicialCover.liftHomotopy turn move) integerCoefficients).hom 0 1 =
      -intervalCover.ιChainComplex liftedEdge := by
    change s ≫ SimplicialObject.Homotopy.ToChainHomotopy.hom (K.whiskerRight F) 0 1 = _
    rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp only [Preadditive.comp_neg, SimplicialObject.Homotopy.whiskerRight_h]
    congr 1
    change s ≫ (∑ i : Fin 1, (-1 : ℤ) ^ i.val • F.map (K.h i)) =
      intervalCover.ιChainComplex liftedEdge
    rw [Fin.sum_univ_one]
    change s ≫ ((1 : ℤ) • F.map (K.h (0 : Fin 1))) = _
    rw [one_smul]
    change Limits.Sigma.ι (fun _ : startCover _⦋0⦌ ↦ integerCoefficients) liftedVertex ≫
        Limits.Sigma.map' (K.h (0 : Fin 1)) (fun _ ↦ 𝟙 integerCoefficients) =
      Limits.Sigma.ι (fun _ : intervalCover _⦋1⦌ ↦ integerCoefficients) liftedEdge
    rw [Limits.Sigma.ι_comp_map', Category.id_comp, hK]
  exact ConcreteCategory.congr_hom hs (ULift.up 1)
