module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter4.Idempotents
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter4.SubcomplexNatFiltration
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary

/-!
# Retraction diagrams and inner anodyneness of `Ret ⊆ Idem⁺`

HTT Definition 4.4.5.4, Remark 4.4.5.5, Proposition 4.4.5.6, Corollary 4.4.5.7, and
Lemma 4.4.5.8 (April 9, 2017, printed pp. 304–306,
[PDF pp. 322–324](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=322)).

* **Definition 4.4.5.4.** For a simplicial set `C`, idempotents (`Idem ⟶ C`), weak retraction
  diagrams (`Ret ⟶ C`), and strong retraction diagrams (`Idem⁺ ⟶ C`) are the vertices of the
  functor simplicial sets `idempotentCategory C`, `weakRetractionCategory C`, and
  `strongRetractionCategory C`, each of which is a quasicategory whenever `C` is a quasicategory.
* **Remark 4.4.5.5.** By the pushout description `isPushout_ret`, weak retraction diagrams in `C`
  correspond bijectively to `2`-simplices of `C` whose long edge `δ₁` is degenerate
  (`weakRetractionDiagramEquiv`). Every weak retraction diagram induces a retraction in the
  homotopy category `hC`, and when `C` is a quasicategory every retraction in `hC` lifts to a weak
  retraction diagram. Likewise, by the Eilenberg–Zilber description of `Idem` in Remark 4.4.5.3,
  idempotents `Idem ⟶ C` correspond bijectively to face-compatible sequences of simplices
  `(xₙ ∈ Cₙ)` with `δᵢ x_{n+1} = xₙ` (`idempotentEquivSequence`), yielding an object `X ∈ C` and
  an endomorphism `e : X ⟶ X` with `e ≫ e = e` in `hC`.
* **Lemma 4.4.5.8.** For any `J : Finset (Fin (n + 1))` and `i < j < k` with `i, k ∈ J` and
  `j ∉ J`, the subcomplex `simplexAvoidingFace J ⊆ Δⁿ` of simplices whose vertex sets do not
  contain `J` is inner anodyne (`innerAnodyneExtensions_simplexAvoidingFace`), proved via
  `SimplexFacePairing.innerAnodyneExtensions` with constant pivot `j` and cardinality rank.
* **Proposition 4.4.5.6.** The inclusion `Ret ⊆ Idem⁺` is inner anodyne
  (`innerAnodyneExtensions_ret`). Following the source, `retFiltration m ⊆ Idem⁺` consists of
  simplices with no `(m + 1)`-vertex chain of `e`-arrows (capturing the source's `(m - 1)`-skeleton
  condition on the pullback to `Idem`). Then `retFiltration 1 = Ret`, each step
  `retFiltration (m - 1) ⊆ retFiltration m` (`m ≥ 2`) is a pushout of Lemma 4.4.5.8 along the
  alternating `(2m)`-simplex `Y → X → Y → ⋯ → Y`, and `Idem⁺` is the sequential colimit of the
  filtration.
* **Corollary 4.4.5.7.** For any quasicategory `C`, the restriction map
  `strongRetractionCategory C ⟶ weakRetractionCategory C` is a trivial Kan fibration
  (`rlp_monomorphisms_strongRetractionToWeakRetraction`), and in particular every weak retraction
  diagram extends to a strong retraction diagram (`exists_strongRetractionDiagram_extending`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

universe u

namespace HigherToposTheory

open WalkingRetract

/-! ### HTT Definition 4.4.5.4: idempotents and retraction diagrams -/

/-- An idempotent in `C` is a map `Idem ⟶ C` (HTT Definition 4.4.5.4(1)). -/
abbrev Idempotent (C : SSet.{u}) : Type u := (Idem : SSet.{u}) ⟶ C

/-- A weak retraction diagram in `C` is a map `Ret ⟶ C` (HTT Definition 4.4.5.4(2)). -/
abbrev WeakRetractionDiagram (C : SSet.{u}) : Type u := (Ret.{u} : SSet.{u}) ⟶ C

/-- A strong retraction diagram in `C` is a map `Idem⁺ ⟶ C` (HTT Definition 4.4.5.4(3)). -/
abbrev StrongRetractionDiagram (C : SSet.{u}) : Type u := IdemPlus.{u} ⟶ C

/-- The simplicial set `Fun(Idem, C)` of idempotents in `C` (HTT Definition 4.4.5.4(1)). -/
abbrev idempotentCategory (C : SSet.{u}) : SSet.{u} :=
  functorSimplicialSet (Idem : SSet.{u}) C

/-- The simplicial set `Fun(Ret, C)` of weak retraction diagrams in `C`
(HTT Definition 4.4.5.4(2)). -/
abbrev weakRetractionCategory (C : SSet.{u}) : SSet.{u} :=
  functorSimplicialSet (Ret.{u} : SSet.{u}) C

/-- The simplicial set `Fun(Idem⁺, C)` of strong retraction diagrams in `C`
(HTT Definition 4.4.5.4(3)). -/
abbrev strongRetractionCategory (C : SSet.{u}) : SSet.{u} :=
  functorSimplicialSet IdemPlus.{u} C

/-- When `C` is a quasicategory, `Fun(Idem, C)` is a quasicategory. -/
theorem idempotentCategory_quasicategory (C : SSet.{u}) [C.Quasicategory] :
    (idempotentCategory C).Quasicategory :=
  functorSimplicialSet_quasicategory _ C

/-- When `C` is a quasicategory, `Fun(Ret, C)` is a quasicategory. -/
theorem weakRetractionCategory_quasicategory (C : SSet.{u}) [C.Quasicategory] :
    (weakRetractionCategory C).Quasicategory :=
  functorSimplicialSet_quasicategory _ C

/-- When `C` is a quasicategory, `Fun(Idem⁺, C)` is a quasicategory. -/
theorem strongRetractionCategory_quasicategory (C : SSet.{u}) [C.Quasicategory] :
    (strongRetractionCategory C).Quasicategory :=
  functorSimplicialSet_quasicategory _ C

/-- The restriction map `Fun(Idem⁺, C) ⟶ Fun(Ret, C)` from strong to weak retraction diagrams. -/
noncomputable def strongRetractionToWeakRetraction (C : SSet.{u}) :
    strongRetractionCategory C ⟶ weakRetractionCategory C :=
  (MonoidalClosed.pre Ret.{u}.ι).app C

/-- The restriction map `Fun(Idem⁺, C) ⟶ Fun(Idem, C)` from strong retraction diagrams to
idempotents. -/
noncomputable def strongRetractionToIdempotent (C : SSet.{u}) :
    strongRetractionCategory C ⟶ idempotentCategory C :=
  (MonoidalClosed.pre idemToIdemPlus.{u}).app C

/-! ### HTT Remark 4.4.5.5: explicit descriptions of weak retractions and idempotents -/

/-- A `2`-simplex of `C` whose long edge `δ₁` is degenerate at a vertex `y`. -/
structure WeakRetractionSimplex (C : SSet.{u}) where
  simplex : C _⦋2⦌
  vertexY : C _⦋0⦌
  longEdge_eq : C.δ (1 : Fin 3) simplex = C.σ (0 : Fin 1) vertexY

namespace WeakRetractionSimplex

theorem vertexY_eq {C : SSet.{u}} (w : WeakRetractionSimplex C) :
    w.vertexY = C.δ (0 : Fin 2) (C.δ (1 : Fin 3) w.simplex) := by
  rw [w.longEdge_eq]
  change w.vertexY = C.map (SimplexCategory.δ (0 : Fin 2)).op (C.map (SimplexCategory.σ 0).op w.vertexY)
  have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    ext k; fin_cases k; rfl
  rw [← Functor.map_comp_apply, ← op_comp, h, op_id, Functor.map_id_apply]

@[ext]
theorem ext {C : SSet.{u}} {w₁ w₂ : WeakRetractionSimplex C} (h : w₁.simplex = w₂.simplex) :
    w₁ = w₂ := by
  have hy : w₁.vertexY = w₂.vertexY := by
    rw [w₁.vertexY_eq, w₂.vertexY_eq, h]
  cases w₁; cases w₂
  dsimp at h hy
  subst h hy
  rfl

end WeakRetractionSimplex

private theorem terminal_from_stdSimplex_one_eq_σ :
    SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
      SSet.stdSimplex.σ (0 : Fin 1) :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **HTT Remark 4.4.5.5 (weak retraction diagrams).** A weak retraction diagram `Ret ⟶ C`
corresponds bijectively to a `2`-simplex of `C` whose long edge `δ₁` is degenerate at a vertex
`y`. -/
noncomputable def weakRetractionDiagramEquiv (C : SSet.{u}) :
    WeakRetractionDiagram C ≃ WeakRetractionSimplex C where
  toFun f :=
    { simplex := SSet.yonedaEquiv (retractSimplexToRet ≫ f)
      vertexY := SSet.yonedaEquiv (retVertexY ≫ f)
      longEdge_eq := by
        change C.map (SimplexCategory.δ (1 : Fin 3)).op (SSet.yonedaEquiv (retractSimplexToRet ≫ f)) =
          C.map (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv (retVertexY ≫ f))
        rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality]
        congr 1
        change SSet.stdSimplex.δ (1 : Fin 3) ≫ (retractSimplexToRet ≫ f) =
          SSet.stdSimplex.σ (0 : Fin 1) ≫ (retVertexY ≫ f)
        rw [← terminal_from_stdSimplex_one_eq_σ, ← Category.assoc, ← Category.assoc, retVertexY_w] }
  invFun w :=
    isPushout_ret.desc (SSet.yonedaEquiv.symm w.vertexY) (SSet.yonedaEquiv.symm w.simplex) (by
      apply SSet.yonedaEquiv.injective
      rw [terminal_from_stdSimplex_one_eq_σ]
      change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          SSet.yonedaEquiv.symm w.vertexY) =
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          SSet.yonedaEquiv.symm w.simplex)
      rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact w.longEdge_eq.symm)
  left_inv f := by
    apply isPushout_ret.hom_ext
    · rw [isPushout_ret.inl_desc, Equiv.symm_apply_apply]
    · rw [isPushout_ret.inr_desc, Equiv.symm_apply_apply]
  right_inv w := by
    apply WeakRetractionSimplex.ext
    change SSet.yonedaEquiv (retractSimplexToRet ≫ _) = w.simplex
    rw [isPushout_ret.inr_desc, Equiv.apply_symm_apply]

@[simp]
theorem weakRetractionDiagramEquiv_simplex (C : SSet.{u}) (f : WeakRetractionDiagram C) :
    (weakRetractionDiagramEquiv C f).simplex = SSet.yonedaEquiv (retractSimplexToRet ≫ f) := by
  rfl

/-- The vertex `X` lies in `Ret`. -/
theorem nerveVertex_X_mem_ret : nerveVertex X ∈ Ret.{u}.obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1),
    ComposableArrows.ext₀ rfl⟩

/-- The image of `Y` under a weak retraction diagram `f : Ret ⟶ C`. -/
def WeakRetractionDiagram.objY {C : SSet.{u}} (f : WeakRetractionDiagram C) : C _⦋0⦌ :=
  f.app (op ⦋0⦌) ⟨nerveVertex Y, nerveVertex_Y_mem_ret⟩

/-- The image of `X` under a weak retraction diagram `f : Ret ⟶ C`. -/
def WeakRetractionDiagram.objX {C : SSet.{u}} (f : WeakRetractionDiagram C) : C _⦋0⦌ :=
  f.app (op ⦋0⦌) ⟨nerveVertex X, nerveVertex_X_mem_ret⟩

private theorem weakRetractionSimplex_vertices {C : SSet.{u}} (w : WeakRetractionSimplex C) :
    C.δ (1 : Fin 2) (C.δ (2 : Fin 3) w.simplex) = w.vertexY ∧
      C.δ (0 : Fin 2) (C.δ (0 : Fin 3) w.simplex) = w.vertexY ∧
      C.δ (0 : Fin 2) (C.δ (2 : Fin 3) w.simplex) = C.δ (1 : Fin 2) (C.δ (0 : Fin 3) w.simplex) := by
  have h12 : C.δ (1 : Fin 2) (C.δ (2 : Fin 3) w.simplex) = C.δ (1 : Fin 2) (C.δ (1 : Fin 3) w.simplex) := by
    change C.map (SimplexCategory.δ (1 : Fin 2)).op (C.map (SimplexCategory.δ (2 : Fin 3)).op w.simplex) =
      C.map (SimplexCategory.δ (1 : Fin 2)).op (C.map (SimplexCategory.δ (1 : Fin 3)).op w.simplex)
    have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext k; fin_cases k; rfl
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
  have h00 : C.δ (0 : Fin 2) (C.δ (0 : Fin 3) w.simplex) = C.δ (0 : Fin 2) (C.δ (1 : Fin 3) w.simplex) := by
    change C.map (SimplexCategory.δ (0 : Fin 2)).op (C.map (SimplexCategory.δ (0 : Fin 3)).op w.simplex) =
      C.map (SimplexCategory.δ (0 : Fin 2)).op (C.map (SimplexCategory.δ (1 : Fin 3)).op w.simplex)
    have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext k; fin_cases k; rfl
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
  have h02 : C.δ (0 : Fin 2) (C.δ (2 : Fin 3) w.simplex) = C.δ (1 : Fin 2) (C.δ (0 : Fin 3) w.simplex) := by
    change C.map (SimplexCategory.δ (0 : Fin 2)).op (C.map (SimplexCategory.δ (2 : Fin 3)).op w.simplex) =
      C.map (SimplexCategory.δ (1 : Fin 2)).op (C.map (SimplexCategory.δ (0 : Fin 3)).op w.simplex)
    have h : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      ext k; fin_cases k; rfl
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
  refine ⟨?_, ?_, h02⟩
  · rw [h12, w.longEdge_eq]
    change C.map (SimplexCategory.δ (1 : Fin 2)).op (C.map (SimplexCategory.σ (0 : Fin 1)).op w.vertexY) = _
    have h : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
      ext k; fin_cases k; rfl
    rw [← Functor.map_comp_apply, ← op_comp, h, op_id, Functor.map_id_apply]
  · rw [h00, ← w.vertexY_eq]

private theorem weakRetractionDiagram_objY_eq {C : SSet.{u}} (f : WeakRetractionDiagram C) :
    f.objY = (weakRetractionDiagramEquiv C f).vertexY := by
  change f.app (op ⦋0⦌) ⟨nerveVertex Y, nerveVertex_Y_mem_ret⟩ =
    f.app (op ⦋0⦌) (SSet.yonedaEquiv retVertexY)
  rfl

private theorem weakRetractionDiagram_objX_eq {C : SSet.{u}} (f : WeakRetractionDiagram C) :
    f.objX = C.δ (0 : Fin 2) (C.δ (2 : Fin 3) (weakRetractionDiagramEquiv C f).simplex) := by
  change f.app (op ⦋0⦌) ⟨nerveVertex X, nerveVertex_X_mem_ret⟩ =
    C.map (SimplexCategory.δ (0 : Fin 2)).op
      (C.map (SimplexCategory.δ (2 : Fin 3)).op (SSet.yonedaEquiv (retractSimplexToRet ≫ f)))
  rw [← Functor.map_comp_apply, ← op_comp, SSet.yonedaEquiv_naturality]
  change f.app (op ⦋0⦌) ⟨nerveVertex X, nerveVertex_X_mem_ret⟩ =
    f.app (op ⦋0⦌) (retractSimplexToRet.app (op ⦋0⦌)
      ((SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))).app
        (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))
  congr 1
  apply Subtype.ext
  exact ComposableArrows.ext₀ rfl

/-- **HTT Remark 4.4.5.5.** Every weak retraction diagram `f : Ret ⟶ C` exhibits `f(Y)` as a
retract of `f(X)` in the homotopy category `hC`. -/
noncomputable def WeakRetractionDiagram.retractInHomotopyCategory {C : SSet.{u}}
    (f : WeakRetractionDiagram C) :
    CategoryTheory.Retract (SSet.HomotopyCategory.mk f.objY)
      (SSet.HomotopyCategory.mk f.objX) := by
  let w := weakRetractionDiagramEquiv C f
  have hv := weakRetractionSimplex_vertices w
  have hY : f.objY = w.vertexY := weakRetractionDiagram_objY_eq f
  have hX : f.objX = C.δ (0 : Fin 2) (C.δ (2 : Fin 3) w.simplex) := weakRetractionDiagram_objX_eq f
  let e₀₁ : SSet.Edge f.objY f.objX :=
    .mk (C.δ (2 : Fin 3) w.simplex) (hv.1.trans hY.symm) hX.symm
  let e₁₂ : SSet.Edge f.objX f.objY :=
    .mk (C.δ (0 : Fin 3) w.simplex) (hv.2.2.symm.trans hX.symm) (hv.2.1.trans hY.symm)
  let e₀₂ : SSet.Edge f.objY f.objY :=
    .mk (C.δ (1 : Fin 3) w.simplex)
      (by rw [w.longEdge_eq]; exact (SSet.Edge.id w.vertexY).src_eq.trans hY.symm)
      (by rw [w.longEdge_eq]; exact (SSet.Edge.id w.vertexY).tgt_eq.trans hY.symm)
  have hcomp : SSet.HomotopyCategory.homMk e₀₁ ≫ SSet.HomotopyCategory.homMk e₁₂ =
      SSet.HomotopyCategory.homMk e₀₂ := by
    let cs : SSet.Truncated.Edge.CompStruct (X := (SSet.truncation 2).obj C)
        (x₀ := f.objY) (x₁ := f.objX) (x₂ := f.objY)
        (.mk (C.δ (2 : Fin 3) w.simplex) (by exact e₀₁.src_eq) (by exact e₀₁.tgt_eq))
        (.mk (C.δ (0 : Fin 3) w.simplex) (by exact e₁₂.src_eq) (by exact e₁₂.tgt_eq))
        (.mk (C.δ (1 : Fin 3) w.simplex) (by exact e₀₂.src_eq) (by exact e₀₂.tgt_eq)) :=
      { simplex := w.simplex, d₂ := rfl, d₀ := rfl, d₁ := rfl }
    exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs
  have he₀₂ : e₀₂ = SSet.Edge.id f.objY := by
    apply SSet.Edge.ext
    change C.δ (1 : Fin 3) w.simplex = C.σ (0 : Fin 1) f.objY
    rw [hY, w.longEdge_eq]
  exact
    { i := SSet.HomotopyCategory.homMk e₀₁
      r := SSet.HomotopyCategory.homMk e₁₂
      retract := by
        rw [hcomp, he₀₂]
        exact SSet.Truncated.HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj C) f.objY }

private theorem homMk_eq_of_edge_eq {C : SSet.{u}} {x₁ y₁ x₂ y₂ : C _⦋0⦌}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂) (he : e₁.edge = e₂.edge) :
    SSet.HomotopyCategory.homMk e₁ =
      eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫ SSet.HomotopyCategory.homMk e₂ ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  congr 1
  exact SSet.Edge.ext he

/-- **HTT Remark 4.4.5.5 (converse for quasicategories).** Every retract `y → x → y` in the
homotopy category of a quasicategory `C` lifts to a weak retraction diagram `f : Ret ⟶ C`
representing the same retraction in `hC`. -/
theorem exists_weakRetractionDiagram_of_retract {C : SSet.{u}} [C.Quasicategory]
    {y x : C _⦋0⦌}
    (R : CategoryTheory.Retract (SSet.HomotopyCategory.mk y) (SSet.HomotopyCategory.mk x)) :
    ∃ f : WeakRetractionDiagram C,
      ∃ (hy : f.objY = y) (hx : f.objX = x),
        (f.retractInHomotopyCategory.i =
          eqToHom (congrArg SSet.HomotopyCategory.mk hy) ≫ R.i ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hx.symm)) ∧
        (f.retractInHomotopyCategory.r =
          eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫ R.r ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm)) := by
  let F := toEdgeHomotopyCategory C
  let G := fromEdgeHomotopyCategory C
  have hFG : F ⋙ G = 𝟭 C.HomotopyCategory :=
    congrArg Cat.Hom.toFunctor (homotopyCategoryIsoEdgeHomotopyCategory C).hom_inv_id
  have hGF : ∀ {a b : C.HomotopyCategory} (u : a ⟶ b), G.map (F.map u) = u := by
    intro a b u
    induction a using SSet.HomotopyCategory.rec with
    | mk va =>
    induction b using SSet.HomotopyCategory.rec with
    | mk vb =>
    have h : G.map (F.map u) = eqToHom (rfl : (F ⋙ G).obj _ = _) ≫ u ≫
        eqToHom (rfl : _ = (F ⋙ G).obj _) :=
      CategoryTheory.Functor.congr_hom hFG u
    exact h.trans (by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
      exact Category.comp_id u)
  obtain ⟨ei, hei⟩ := Quot.exists_rep (F.map R.i)
  obtain ⟨er, her⟩ := Quot.exists_rep (F.map R.r)
  have hfac : SSet.Truncated.HomotopyCategory₂.homMk ei ≫
      SSet.Truncated.HomotopyCategory₂.homMk er =
      SSet.Truncated.HomotopyCategory₂.homMk
        (SSet.Truncated.Edge.id (F.obj (SSet.HomotopyCategory.mk y)).pt) := by
    have hei' : SSet.Truncated.HomotopyCategory₂.homMk ei = F.map R.i := hei
    have her' : SSet.Truncated.HomotopyCategory₂.homMk er = F.map R.r := her
    rw [hei', her', ← F.map_comp, R.retract, F.map_id]
    exact (SSet.Truncated.HomotopyCategory₂.homMk_id _).symm
  let cs := SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hfac
  let w : WeakRetractionSimplex C :=
    { simplex := cs.simplex
      vertexY := y
      longEdge_eq := cs.d₁ }
  let f : WeakRetractionDiagram C := (weakRetractionDiagramEquiv C).symm w
  have hw : weakRetractionDiagramEquiv C f = w := Equiv.apply_symm_apply _ w
  have hd₂ : C.δ (2 : Fin 3) cs.simplex = ei.edge := cs.d₂
  have hd₀ : C.δ (0 : Fin 3) cs.simplex = er.edge := cs.d₀
  have hy : f.objY = y := (weakRetractionDiagram_objY_eq f).trans (by rw [hw])
  have hx : f.objX = x := (weakRetractionDiagram_objX_eq f).trans (by
    rw [hw]
    change C.δ (0 : Fin 2) (C.δ (2 : Fin 3) cs.simplex) = x
    rw [hd₂]
    exact ei.tgt_eq)
  have hRi : R.i = SSet.HomotopyCategory.homMk
      (SSet.Edge.mk ei.edge (by exact ei.src_eq) (by exact ei.tgt_eq)) := by
    rw [← hGF R.i, ← hei]
    exact SSet.Truncated.HomotopyCategory₂.desc_map_homMk
      SSet.Truncated.HomotopyCategory.mk
      (fun e ↦ SSet.Truncated.HomotopyCategory.homMk e)
      (fun z ↦ SSet.Truncated.HomotopyCategory.homMk_id z)
      (fun t ↦ SSet.Truncated.HomotopyCategory.homMk_comp_homMk t) ei
  have hRr : R.r = SSet.HomotopyCategory.homMk
      (SSet.Edge.mk er.edge (by exact er.src_eq) (by exact er.tgt_eq)) := by
    rw [← hGF R.r, ← her]
    exact SSet.Truncated.HomotopyCategory₂.desc_map_homMk
      SSet.Truncated.HomotopyCategory.mk
      (fun e ↦ SSet.Truncated.HomotopyCategory.homMk e)
      (fun z ↦ SSet.Truncated.HomotopyCategory.homMk_id z)
      (fun t ↦ SSet.Truncated.HomotopyCategory.homMk_comp_homMk t) er
  refine ⟨f, hy, hx, ?_, ?_⟩
  · rw [hRi]
    exact homMk_eq_of_edge_eq hy hx _ _ (by
      change C.δ (2 : Fin 3) (weakRetractionDiagramEquiv C f).simplex = ei.edge
      rw [hw]
      exact hd₂)
  · rw [hRr]
    exact homMk_eq_of_edge_eq hx hy _ _ (by
      change C.δ (0 : Fin 3) (weakRetractionDiagramEquiv C f).simplex = er.edge
      rw [hw]
      exact hd₀)

/-- A face-compatible sequence of simplices of `C`, one in each dimension `n ≥ 0`, with
`δᵢ(x_{n+1}) = xₙ` for all `i : Fin (n + 2)` (HTT Remark 4.4.5.5). -/
structure IdempotentSequence (C : SSet.{u}) where
  simplex : ∀ n : ℕ, C _⦋n⦌
  δ_simplex : ∀ (n : ℕ) (i : Fin (n + 2)), C.δ i (simplex (n + 1)) = simplex n

namespace IdempotentSequence

@[ext]
theorem ext {C : SSet.{u}} {s₁ s₂ : IdempotentSequence C}
    (h : ∀ n, s₁.simplex n = s₂.simplex n) : s₁ = s₂ := by
  cases s₁; cases s₂
  congr
  funext n
  exact h n

theorem map_mono {C : SSet.{u}} (s : IdempotentSequence C) {m m' : ℕ}
    (i : ⦋m'⦌ ⟶ ⦋m⦌) [Mono i] : C.map i.op (s.simplex m) = s.simplex m' := by
  induction m generalizing m' with
  | zero =>
    obtain rfl : m' = 0 := Nat.le_zero.1 (SimplexCategory.len_le_of_mono i)
    rw [SimplexCategory.eq_id_of_mono i, op_id, Functor.map_id_apply]
  | succ m ih =>
    by_cases hs : Function.Surjective i.toOrderHom
    · have : Epi i := SimplexCategory.epi_iff_surjective.2 hs
      obtain rfl : m' = m + 1 :=
        le_antisymm (SimplexCategory.len_le_of_mono i) (SimplexCategory.len_le_of_epi i)
      rw [SimplexCategory.eq_id_of_mono i, op_id, Functor.map_id_apply]
    · obtain ⟨j, θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective i hs
      have : Mono θ := mono_of_mono θ (SimplexCategory.δ j)
      rw [op_comp, Functor.map_comp_apply]
      change C.map θ.op (C.δ j (s.simplex (m + 1))) = s.simplex m'
      rw [s.δ_simplex m j]
      exact ih θ

end IdempotentSequence

private theorem idem_δ_idemChainE (n : ℕ) (i : Fin (n + 2)) :
    (Idem : SSet.{u}).δ i (idemChainE (n + 1)) = idemChainE n :=
  (idem_mem_nonDegenerate_iff _).1
    (idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).2 rfl))

private theorem idem_hasUniqueNonDegenerate :
    HasUniqueNonDegenerateSimplices (Idem : SSet.{u}) :=
  existsUnique_idem_nonDegenerate

private theorem idem_simplex_eq (n : ℕ) :
    idem_hasUniqueNonDegenerate.{u}.simplex n = idemChainE n :=
  (idem_hasUniqueNonDegenerate.{u}.eq_simplex ((idem_mem_nonDegenerate_iff _).2 rfl)).symm

private theorem exists_idempotentOfSequenceVal {C : SSet.{u}} (s : IdempotentSequence C)
    {n : ℕ} (y : (Idem : SSet.{u}) _⦋n⦌) :
    ∃ z : C _⦋n⦌, ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌),
      Epi f ∧ y = (Idem : SSet.{u}).map f.op (idemChainE m) ∧ z = C.map f.op (s.simplex m) := by
  obtain ⟨m, f, hf, hy⟩ := idem_hasUniqueNonDegenerate.{u}.exists_eq_map_simplex y
  rw [idem_simplex_eq m] at hy
  exact ⟨_, m, f, hf, hy, rfl⟩

private noncomputable def idempotentOfSequenceVal {C : SSet.{u}} (s : IdempotentSequence C)
    {n : ℕ} (y : (Idem : SSet.{u}) _⦋n⦌) : C _⦋n⦌ :=
  (exists_idempotentOfSequenceVal s y).choose

private theorem idempotentOfSequenceVal_eq {C : SSet.{u}} (s : IdempotentSequence C)
    {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] :
    idempotentOfSequenceVal s ((Idem : SSet.{u}).map f.op (idemChainE m)) =
      C.map f.op (s.simplex m) := by
  obtain ⟨m₂, f₂, hf₂, hy₂, hz⟩ :=
    (exists_idempotentOfSequenceVal s ((Idem : SSet.{u}).map f.op (idemChainE m))).choose_spec
  obtain rfl : m = m₂ := (Idem : SSet.{u}).unique_nonDegenerate_dim _ f
    ⟨_, (idem_mem_nonDegenerate_iff _).2 rfl⟩ rfl f₂
    ⟨_, (idem_mem_nonDegenerate_iff _).2 rfl⟩ hy₂
  obtain rfl : f = f₂ := (Idem : SSet.{u}).unique_nonDegenerate_map _ f
    ⟨_, (idem_mem_nonDegenerate_iff _).2 rfl⟩ rfl f₂
    ⟨_, (idem_mem_nonDegenerate_iff _).2 rfl⟩ hy₂
  exact hz

private noncomputable def idempotentOfSequence {C : SSet.{u}} (s : IdempotentSequence C) :
    Idempotent C where
  app d := ↾fun y ↦ idempotentOfSequenceVal s (n := d.unop.len) y
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ ⟨g⟩
    ext y
    obtain ⟨m, f, hf, hy⟩ := idem_hasUniqueNonDegenerate.{u}.exists_eq_map_simplex y
    rw [idem_simplex_eq m] at hy
    rw [hy]
    change idempotentOfSequenceVal s ((Idem : SSet.{u}).map g.op ((Idem : SSet.{u}).map f.op (idemChainE m))) =
      C.map g.op (idempotentOfSequenceVal s ((Idem : SSet.{u}).map f.op (idemChainE m)))
    rw [idempotentOfSequenceVal_eq]
    have hcompIdem : (Idem : SSet.{u}).map g.op ((Idem : SSet.{u}).map f.op (idemChainE m)) =
        (Idem : SSet.{u}).map (g ≫ f).op (idemChainE m) :=
      (Functor.map_comp_apply (Idem : SSet.{u}) f.op g.op (idemChainE m)).symm
    have hcompC : C.map g.op (C.map f.op (s.simplex m)) = C.map (g ≫ f).op (s.simplex m) :=
      (Functor.map_comp_apply C f.op g.op (s.simplex m)).symm
    rw [hcompIdem, hcompC]
    have hIdem : (Idem : SSet.{u}).map (g ≫ f).op (idemChainE m) =
        (Idem : SSet.{u}).map (factorThruImage (g ≫ f)).op (idemChainE (image (g ≫ f)).len) := by
      have h := idem_hasUniqueNonDegenerate.{u}.map_simplex_eq
        (fun n i x hx ↦ idem_δ_mem_nonDegenerate i hx) (g ≫ f)
      simpa only [idem_simplex_eq] using h
    rw [hIdem]
    have hval := idempotentOfSequenceVal_eq s (m := (image (g ≫ f)).len) (factorThruImage (g ≫ f))
    rw [hval]
    have hfac : C.map (g ≫ f).op (s.simplex m) =
        C.map (factorThruImage (g ≫ f)).op (C.map (image.ι (g ≫ f)).op (s.simplex m)) := by
      conv_lhs => rw [← image.fac (g ≫ f)]
      exact Functor.map_comp_apply C (image.ι (g ≫ f)).op (factorThruImage (g ≫ f)).op (s.simplex m)
    rw [hfac, s.map_mono (m' := (image (g ≫ f)).len) (image.ι (g ≫ f))]

/-- **HTT Remark 4.4.5.5 (idempotents).** To give an idempotent `F : Idem ⟶ C` is equivalent to
giving a sequence of simplices `xₙ ∈ Cₙ` (`n ≥ 0`) with `δᵢ(x_{n+1}) = xₙ` for all `i`. -/
noncomputable def idempotentEquivSequence (C : SSet.{u}) :
    Idempotent C ≃ IdempotentSequence C where
  toFun F :=
    { simplex := fun n ↦ F.app (op ⦋n⦌) (idemChainE n)
      δ_simplex := fun n i ↦ by
        have hnat := NatTrans.naturality_apply F (SimplexCategory.δ i).op (idemChainE (n + 1))
        exact hnat.symm.trans (congrArg (F.app (op ⦋n⦌)) (idem_δ_idemChainE n i)) }
  invFun := idempotentOfSequence
  left_inv F := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    ext y
    obtain ⟨m, f, hf, hy⟩ := idem_hasUniqueNonDegenerate.{u}.exists_eq_map_simplex y
    rw [idem_simplex_eq m] at hy
    rw [hy]
    change idempotentOfSequenceVal _ ((Idem : SSet.{u}).map f.op (idemChainE m)) =
      F.app (op ⦋n⦌) ((Idem : SSet.{u}).map f.op (idemChainE m))
    rw [idempotentOfSequenceVal_eq]
    exact (NatTrans.naturality_apply F f.op (idemChainE m)).symm
  right_inv s := by
    ext n
    change idempotentOfSequenceVal s (idemChainE n) = s.simplex n
    have hid : idemChainE.{u} n = (Idem : SSet.{u}).map (𝟙 ⦋n⦌).op (idemChainE n) :=
      (Functor.map_id_apply (Idem : SSet.{u}) (op ⦋n⦌) (idemChainE n)).symm
    conv_lhs => rw [hid]
    rw [idempotentOfSequenceVal_eq]
    exact Functor.map_id_apply C (op ⦋n⦌) (s.simplex n)

@[simp]
theorem idempotentEquivSequence_simplex (C : SSet.{u}) (F : Idempotent C) (n : ℕ) :
    (idempotentEquivSequence C F).simplex n = F.app (op ⦋n⦌) (idemChainE n) := by
  rfl

/-- The underlying object `X = F(0)` of an idempotent `F : Idem ⟶ C`. -/
def Idempotent.obj {C : SSet.{u}} (F : Idempotent C) : C _⦋0⦌ :=
  F.app (op ⦋0⦌) (idemChainE 0)

/-- The underlying endomorphism `e : X ⟶ X` in `hC` of an idempotent `F : Idem ⟶ C`. -/
noncomputable def Idempotent.homInHomotopyCategory {C : SSet.{u}} (F : Idempotent C) :
    SSet.HomotopyCategory.mk F.obj ⟶ SSet.HomotopyCategory.mk F.obj :=
  SSet.HomotopyCategory.homMk
    (.mk (F.app (op ⦋1⦌) (idemChainE 1))
      (by exact (idempotentEquivSequence C F).δ_simplex 0 1)
      (by exact (idempotentEquivSequence C F).δ_simplex 0 0))

/-- **HTT Remark 4.4.5.5.** The `2`-simplex of an idempotent `F : Idem ⟶ C` witnesses
`e ≫ e = e` in the homotopy category `hC`. -/
theorem Idempotent.homInHomotopyCategory_idempotent {C : SSet.{u}} (F : Idempotent C) :
    F.homInHomotopyCategory ≫ F.homInHomotopyCategory = F.homInHomotopyCategory := by
  let s := idempotentEquivSequence C F
  let e : ((SSet.truncation 2).obj C).Edge F.obj F.obj :=
    .mk (F.app (op ⦋1⦌) (idemChainE 1))
      (by exact s.δ_simplex 0 1) (by exact s.δ_simplex 0 0)
  let cs : SSet.Truncated.Edge.CompStruct e e e :=
    { simplex := F.app (op ⦋2⦌) (idemChainE 2)
      d₂ := by exact s.δ_simplex 1 2
      d₀ := by exact s.δ_simplex 1 0
      d₁ := by exact s.δ_simplex 1 1 }
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk cs

/-! ### HTT Lemma 4.4.5.8 -/

/-- The subcomplex `K ⊆ Δⁿ` spanned by all simplices whose vertex sets do not contain `J`
(HTT Lemma 4.4.5.8). -/
def simplexAvoidingFace {n : ℕ} (J : Finset (Fin (n + 1))) : (Δ[n] : SSet.{u}).Subcomplex :=
  ⨆ a ∈ J, SSet.stdSimplex.face ({a}ᶜ : Finset (Fin (n + 1)))

theorem mem_simplexAvoidingFace_iff {n d : ℕ} (J : Finset (Fin (n + 1)))
    (f : (Δ[n] : SSet.{u}) _⦋d⦌) :
    f ∈ (simplexAvoidingFace.{u} J).obj (op ⦋d⦌) ↔ ∃ a ∈ J, ∀ b : Fin (d + 1), f b ≠ a := by
  simp only [simplexAvoidingFace, Subfunctor.iSup_obj, Set.mem_iUnion,
    SSet.stdSimplex.mem_face_iff, Finset.mem_compl, Finset.mem_singleton, ne_eq, exists_prop]

theorem face_le_simplexAvoidingFace_iff {n : ℕ} {J : Finset (Fin (n + 1))} (hJ : J.Nonempty)
    (s : Finset (Fin (n + 1))) :
    SSet.stdSimplex.face s ≤ simplexAvoidingFace.{u} J ↔ ¬ J ⊆ s := by
  constructor
  · intro hle hsub
    have hs : s.Nonempty := hJ.mono hsub
    obtain ⟨m, hm⟩ : ∃ m : ℕ, s.card = m + 1 := ⟨s.card - 1, by have := hs.card_pos; omega⟩
    let σ := SSet.stdSimplex.nonDegenerateEquiv'.symm ⟨s, hm⟩
    have hσ : σ.val ∈ (SSet.stdSimplex.face s).obj (op ⦋m⦌) := by
      rw [SSet.stdSimplex.mem_face_iff]
      intro b
      have hmem : σ.val b ∈ (SSet.stdSimplex.nonDegenerateEquiv' σ).val :=
        (SSet.stdSimplex.nonDegenerateEquiv'_iff σ (σ.val b)).2 ⟨b, rfl⟩
      simpa [σ] using hmem
    obtain ⟨a, haJ, ha⟩ := (mem_simplexAvoidingFace_iff J σ.val).1 (hle _ hσ)
    have has : a ∈ (SSet.stdSimplex.nonDegenerateEquiv' σ).val := by
      simp only [σ, Equiv.apply_symm_apply]
      exact hsub haJ
    obtain ⟨b, hb⟩ := (SSet.stdSimplex.nonDegenerateEquiv'_iff σ a).1 has
    exact ha b hb
  · intro hnot
    rw [Finset.not_subset] at hnot
    obtain ⟨a, haJ, has⟩ := hnot
    refine le_trans ?_ (le_iSup₂ (f := fun a (_ : a ∈ J) ↦
      SSet.stdSimplex.face ({a}ᶜ : Finset (Fin (n + 1)))) a haJ)
    rw [SSet.stdSimplex.face_le_face_iff]
    intro x hx
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro hxa
    exact has (hxa ▸ hx)

/-- **HTT Lemma 4.4.5.8.** Let `J ⊆ {0, …, n}` and let `K ⊆ Δⁿ` be the subcomplex of simplices
not containing `Δ^J`. If there exist `0 ≤ i < j < k ≤ n` with `i, k ∈ J` and `j ∉ J`, then
`K ⊆ Δⁿ` is inner anodyne. -/
theorem innerAnodyneExtensions_simplexAvoidingFace {n : ℕ} (J : Finset (Fin (n + 1)))
    {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k)
    (hi : i ∈ J) (hk : k ∈ J) (hj : j ∉ J) :
    SSet.innerAnodyneExtensions (simplexAvoidingFace.{u} J).ι := by
  have hJ : J.Nonempty := ⟨i, hi⟩
  have hmiss (s : Finset (Fin (n + 1))) :
      ¬ SSet.stdSimplex.face s ≤ simplexAvoidingFace.{u} J ↔ J ⊆ s := by
    rw [face_le_simplexAvoidingFace_iff hJ s, not_not]
  let P : LeanFormalizations.Quasicategories.SimplexFacePairing (simplexAvoidingFace.{u} J) :=
    { pivot := fun _ ↦ j
      pivot_insert := fun _ ↦ rfl
      pivot_erase := fun _ ↦ rfl
      missing_insert := fun {s} hs ↦ (hmiss _).2 (((hmiss s).1 hs).trans (Finset.subset_insert j s))
      missing_erase := fun {s} hs ↦ (hmiss _).2 (by
        intro a ha
        exact Finset.mem_erase.2 ⟨fun h ↦ hj (h ▸ ha), (hmiss s).1 hs ha⟩) }
  refine P.innerAnodyneExtensions Finset.card ?_ ?_
  · intro s t _ _ hsj _ hne hsub
    have hst : s ⊆ t := fun a ha ↦
      (Finset.mem_insert.1 (hsub.subset ha)).resolve_left (fun h ↦ hsj (h ▸ ha))
    exact Finset.card_lt_card (ssubset_iff_subset_ne.2 ⟨hst, hne⟩)
  · intro s hs _
    have hJs : J ⊆ s := (hmiss s).1 hs
    exact ⟨⟨i, hJs hi, hij⟩, ⟨k, hJs hk, hjk⟩⟩

/-! ### HTT Proposition 4.4.5.6: `Ret ⊆ Idem⁺` is inner anodyne -/

/-- Predicate stating that in a chain `s` of `WalkingRetract`, vertices `a ≤ b` both map to `X`
and the arrow from `a` to `b` is the non-identity idempotent `e`. -/
def isIdempotentArrow {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    (a b : Fin (d + 1)) (hab : a ≤ b) : Prop :=
  ∃ (ha : s.obj a = X) (hb : s.obj b = X),
    eqToHom ha.symm ≫ s.map (homOfLE hab) ≫ eqToHom hb = WalkingRetract.e

private theorem isIdempotentArrow_map {d' d : ℕ} (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (s : ComposableArrows.{u, 0} WalkingRetract d) (a b : Fin (d' + 1)) (hab : a ≤ b) :
    isIdempotentArrow (IdemPlus.{u}.map g.op s) a b hab ↔
      isIdempotentArrow s (g.toOrderHom a) (g.toOrderHom b) (g.toOrderHom.monotone hab) :=
  Iff.rfl

private theorem isIdempotentArrow_of_Y_between {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {a b c : Fin (d + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : s.obj a = X) (hb : s.obj b = Y) (hc : s.obj c = X) :
    isIdempotentArrow s a c (hab.trans hbc) := by
  refine ⟨ha, hc, ?_⟩
  have hf : homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc := Subsingleton.elim _ _
  rw [hf, s.map_comp]
  have h1 : eqToHom ha.symm ≫ s.map (homOfLE hab) ≫ eqToHom hb = WalkingRetract.r :=
    hom_X_Y _
  have h2 : eqToHom hb.symm ≫ s.map (homOfLE hbc) ≫ eqToHom hc = WalkingRetract.i :=
    hom_Y_X _
  calc
    eqToHom ha.symm ≫ (s.map (homOfLE hab) ≫ s.map (homOfLE hbc)) ≫ eqToHom hc
      = (eqToHom ha.symm ≫ s.map (homOfLE hab) ≫ eqToHom hb) ≫
          (eqToHom hb.symm ≫ s.map (homOfLE hbc) ≫ eqToHom hc) := by simp
    _ = WalkingRetract.r ≫ WalkingRetract.i := by rw [h1, h2]
    _ = WalkingRetract.e := r_comp_i

private theorem isIdempotentArrow_of_left {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {a b c : Fin (d + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : isIdempotentArrow s a b hab) (hc : s.obj c = X) :
    isIdempotentArrow s a c (hab.trans hbc) := by
  obtain ⟨ha, hb, he⟩ := h1
  refine ⟨ha, hc, ?_⟩
  have hf : homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc := Subsingleton.elim _ _
  rw [hf, s.map_comp]
  have hcalc :
      eqToHom ha.symm ≫ (s.map (homOfLE hab) ≫ s.map (homOfLE hbc)) ≫ eqToHom hc =
        WalkingRetract.e ≫ (eqToHom hb.symm ≫ s.map (homOfLE hbc) ≫ eqToHom hc) := by
    rw [← he]; simp
  rw [hcalc]
  rcases hom_X_X (eqToHom hb.symm ≫ s.map (homOfLE hbc) ≫ eqToHom hc) with h | h
  · rw [h, Category.comp_id]
  · rw [h, e_comp_e]

private theorem isIdempotentArrow_of_right {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {a b c : Fin (d + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : s.obj a = X) (h2 : isIdempotentArrow s b c hbc) :
    isIdempotentArrow s a c (hab.trans hbc) := by
  obtain ⟨hb, hc, he⟩ := h2
  refine ⟨ha, hc, ?_⟩
  have hf : homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc := Subsingleton.elim _ _
  rw [hf, s.map_comp]
  have hcalc :
      eqToHom ha.symm ≫ (s.map (homOfLE hab) ≫ s.map (homOfLE hbc)) ≫ eqToHom hc =
        (eqToHom ha.symm ≫ s.map (homOfLE hab) ≫ eqToHom hb) ≫ WalkingRetract.e := by
    rw [← he]; simp
  rw [hcalc]
  rcases hom_X_X (eqToHom ha.symm ≫ s.map (homOfLE hab) ≫ eqToHom hb) with h | h
  · rw [h, Category.id_comp]
  · rw [h, e_comp_e]

private theorem isIdempotentArrow_ne {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {a b : Fin (d + 1)} {hab : a ≤ b} (h : isIdempotentArrow s a b hab) : a ≠ b := by
  rintro rfl
  obtain ⟨ha, hb, he⟩ := h
  have h1 : homOfLE hab = 𝟙 a := Subsingleton.elim _ _
  rw [h1, s.map_id] at he
  simp only [Category.id_comp, eqToHom_trans, eqToHom_refl] at he
  exact e_ne_id he.symm

private theorem isIdempotentArrow_congr {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {a b a' b' : Fin (d + 1)} {hab : a ≤ b} {hab' : a' ≤ b'}
    (ha : a = a') (hb : b = b') (h : isIdempotentArrow s a b hab) :
    isIdempotentArrow s a' b' hab' := by
  subst ha hb
  exact h

/-- Existence of a chain of `k` vertices mapping to `X`, all at most `v`, with every consecutive
arrow equal to `e`. -/
def HasIdemChainLe {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    (v : Fin (d + 1)) (k : ℕ) : Prop :=
  ∃ (c : Fin k → Fin (d + 1)),
    ∃ (hc : StrictMono c),
      (∀ t, s.obj (c t) = X) ∧
      (∀ t, c t ≤ v) ∧
      (∀ (t : ℕ) (ht : t + 1 < k),
        isIdempotentArrow s (c ⟨t, by omega⟩) (c ⟨t + 1, ht⟩)
          (le_of_lt (hc (show (⟨t, by omega⟩ : Fin k) < ⟨t + 1, ht⟩ by simp [Fin.lt_def]))))

/-- Existence of a chain of `k` vertices in `s` mapping to `X` with consecutive arrows `e`. -/
def HasIdemChain {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d) (k : ℕ) : Prop :=
  ∃ (c : Fin k → Fin (d + 1)),
    ∃ (hc : StrictMono c),
      (∀ t, s.obj (c t) = X) ∧
      (∀ (t : ℕ) (ht : t + 1 < k),
        isIdempotentArrow s (c ⟨t, by omega⟩) (c ⟨t + 1, ht⟩)
          (le_of_lt (hc (show (⟨t, by omega⟩ : Fin k) < ⟨t + 1, ht⟩ by simp [Fin.lt_def]))))

private theorem hasIdemChain_iff_exists_le {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    (k : ℕ) : HasIdemChain s k ↔ HasIdemChainLe s (Fin.last d) k := by
  constructor
  · rintro ⟨c, hmono, hX, he⟩
    exact ⟨c, hmono, hX, fun _ ↦ Fin.le_last _, he⟩
  · rintro ⟨c, hmono, hX, -, he⟩
    exact ⟨c, hmono, hX, he⟩

private theorem hasIdemChainLe_mono_k {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v : Fin (d + 1)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasIdemChainLe s v k₂) :
    HasIdemChainLe s v k₁ := by
  obtain ⟨c, hmono, hX, hle, he⟩ := h
  refine ⟨fun t ↦ c ⟨t.1, by omega⟩, fun a b hab ↦ hmono hab, fun t ↦ hX _, fun t ↦ hle _, ?_⟩
  intro t ht
  exact he t (by omega)

private theorem hasIdemChainLe_mono_v {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v w : Fin (d + 1)} (hvw : v ≤ w) {k : ℕ} (h : HasIdemChainLe s v k) :
    HasIdemChainLe s w k := by
  obtain ⟨c, hmono, hX, hle, he⟩ := h
  exact ⟨c, hmono, hX, fun t ↦ (hle t).trans hvw, he⟩

private theorem hasIdemChainLe_zero {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    (v : Fin (d + 1)) : HasIdemChainLe s v 0 :=
  ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩

private theorem hasIdemChainLe_le_card {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v : Fin (d + 1)} {k : ℕ} (h : HasIdemChainLe s v k) : k ≤ d + 1 := by
  obtain ⟨c, hmono, -, -, -⟩ := h
  have := Fintype.card_le_of_injective c hmono.injective
  simpa using this

private theorem hasIdemChain_map {d' d : ℕ} (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (s : ComposableArrows.{u, 0} WalkingRetract d) {k : ℕ}
    (h : HasIdemChain (IdemPlus.{u}.map g.op s) k) : HasIdemChain s k := by
  obtain ⟨c, hmono, hX, he⟩ := h
  have hmono' : StrictMono (fun t ↦ g.toOrderHom (c t)) := by
    intro a b hab
    have hstep : isIdempotentArrow s (g.toOrderHom (c a)) (g.toOrderHom (c b))
        (g.toOrderHom.monotone (hmono hab).le) := by
      have hsucc : a.1 + 1 ≤ b.1 := hab
      have h1 : isIdempotentArrow (IdemPlus.{u}.map g.op s) (c a) (c ⟨a.1 + 1, by omega⟩)
          (hmono (by simp [Fin.lt_def])).le := he a.1 (by omega)
      have h1' : isIdempotentArrow s (g.toOrderHom (c a)) (g.toOrderHom (c ⟨a.1 + 1, by omega⟩))
          (g.toOrderHom.monotone (hmono (by simp [Fin.lt_def])).le) :=
        (isIdempotentArrow_map g s _ _ _).1 h1
      exact isIdempotentArrow_of_left s
        (g.toOrderHom.monotone (hmono (by simp [Fin.lt_def])).le)
        (g.toOrderHom.monotone (hmono.monotone (show (⟨a.1 + 1, by omega⟩ : Fin k) ≤ b from hsucc)))
        h1' (hX b)
    exact lt_of_le_of_ne (g.toOrderHom.monotone (hmono hab).le) (isIdempotentArrow_ne s hstep)
  refine ⟨fun t ↦ g.toOrderHom (c t), hmono', hX, fun t ht ↦ ?_⟩
  exact (isIdempotentArrow_map g s _ _ _).1 (he t ht)

/-- **Filtration `Ret(m) ⊆ Idem⁺` (proof of HTT Proposition 4.4.5.6).**
For `m ≥ 1`, `retFiltration m` consists of simplices with no `(m + 1)`-vertex chain of `e`-arrows,
capturing the source's `(m - 1)`-skeleton condition on the pullback to `Idem`. -/
def retFiltration (m : ℕ) : IdemPlus.{u}.Subcomplex where
  obj d := Set.ofPred fun (s : ComposableArrows.{u, 0} WalkingRetract d.unop.len) ↦
    ¬ HasIdemChain s (m + 1)
  map g _ hs h := hs (hasIdemChain_map g.unop _ h)

theorem retFiltration_mono : Monotone (retFiltration.{u}) := by
  rintro m₁ m₂ hm ⟨⟨d⟩⟩ s hs h
  let s' : ComposableArrows.{u, 0} WalkingRetract d := s
  exact hs (by
    change HasIdemChain s' (m₁ + 1)
    change HasIdemChain s' (m₂ + 1) at h
    rw [hasIdemChain_iff_exists_le] at h ⊢
    exact hasIdemChainLe_mono_k s' (Nat.add_le_add_right hm 1) h)

/-- The alternating object assignment `Y, X, Y, X, …, Y` on `Fin (2m + 1)`. -/
def altObj {m : ℕ} (i : Fin (2 * m + 1)) : WalkingRetract :=
  if i.1 % 2 = 0 then Y else X

private def altMap {m : ℕ} (i j : Fin (2 * m + 1)) : altObj i ⟶ altObj j :=
  if hi : i.1 % 2 = 0 then
    if hj : j.1 % 2 = 0 then
      eqToHom (by simp [altObj, hi]) ≫ 𝟙 Y ≫ eqToHom (by simp [altObj, hj])
    else
      eqToHom (by simp [altObj, hi]) ≫ WalkingRetract.i ≫ eqToHom (by simp [altObj, hj])
  else
    if hj : j.1 % 2 = 0 then
      eqToHom (by simp [altObj, hi]) ≫ WalkingRetract.r ≫ eqToHom (by simp [altObj, hj])
    else
      eqToHom (by simp [altObj, hi]) ≫ (if i = j then 𝟙 X else WalkingRetract.e) ≫
        eqToHom (by simp [altObj, hj])

/-- The alternating `(2m)`-simplex `τₘ : Δ^{2m} ⟶ Idem⁺` classifying
`Y → X → Y → X → ⋯ → Y` (proof of HTT Proposition 4.4.5.6). -/
def altChain (m : ℕ) : ComposableArrows.{u, 0} WalkingRetract (2 * m) where
  obj := altObj
  map {i j} _ := altMap i j
  map_id i := by
    unfold altMap
    by_cases hi : i.1 % 2 = 0 <;> simp [hi]
  map_comp {i j k} hij hjk := by
    have hij' : i ≤ j := leOfHom hij
    have hjk' : j ≤ k := leOfHom hjk
    unfold altMap
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> by_cases hk : k.1 % 2 = 0
    · simp [hi, hj, hk]
    · simp [hi, hj, hk]
    · simp [hi, hj, hk]
    · by_cases hjk_eq : j = k
      · subst hjk_eq; simp [hi, hj]
      · simp only [hi, hj, hk, hjk_eq, ↓reduceDIte, ↓reduceIte, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc WalkingRetract.i, i_comp_e]
    · simp [hi, hj, hk]
    · have hik : i ≠ k := fun h ↦ by
        subst h
        have : i = j := le_antisymm hij' hjk'
        subst this
        exact hi hj
      simp [hi, hj, hk, hik]
    · by_cases hij_eq : i = j
      · subst hij_eq; simp [hi, hk]
      · simp only [hi, hj, hk, hij_eq, ↓reduceDIte, ↓reduceIte, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc WalkingRetract.e, e_comp_r]
    · by_cases h1 : i = j <;> by_cases h2 : j = k
      · subst h1 h2; simp [hi]
      · subst h1; simp [hi, hk, h2]
      · subst h2; simp [hi, hj, h1]
      · have h3 : i ≠ k := fun hik ↦ h1 (le_antisymm hij' (hik ▸ hjk'))
        simp only [hi, hj, hk, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc WalkingRetract.e, e_comp_e]

/-- The alternating simplex as a map `τₘ : Δ^{2m} ⟶ Idem⁺`. -/
noncomputable def altSimplex (m : ℕ) : (Δ[2 * m] : SSet.{u}) ⟶ IdemPlus.{u} :=
  SSet.yonedaEquiv.symm (altChain m)

theorem altSimplex_app_obj {m d : ℕ} (f : (Δ[2 * m] : SSet.{u}) _⦋d⦌) (v : Fin (d + 1)) :
    ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v = if (f v).1 % 2 = 0 then Y else X := by
  change altObj (f v) = _
  rfl

private theorem altChain_isIdempotentArrow_iff {m : ℕ} (a b : Fin (2 * m + 1)) (hab : a ≤ b) :
    isIdempotentArrow (altChain.{u} m) a b hab ↔ a.1 % 2 = 1 ∧ b.1 % 2 = 1 ∧ a < b := by
  constructor
  · rintro ⟨ha, hb, he⟩
    have ha1 : a.1 % 2 = 1 := by
      dsimp [altChain, altObj] at ha
      by_cases h : a.1 % 2 = 0
      · rw [ite_eq_left h] at ha; exact (X_ne_Y ha.symm).elim
      · omega
    have hb1 : b.1 % 2 = 1 := by
      dsimp [altChain, altObj] at hb
      by_cases h : b.1 % 2 = 0
      · rw [ite_eq_left h] at hb; exact (X_ne_Y hb.symm).elim
      · omega
    exact ⟨ha1, hb1, lt_of_le_of_ne hab (isIdempotentArrow_ne _ ⟨ha, hb, he⟩)⟩
  · rintro ⟨ha1, hb1, hlt⟩
    have ha0 : a.1 % 2 ≠ 0 := by omega
    have hb0 : b.1 % 2 ≠ 0 := by omega
    have ha : (altChain.{u} m).obj a = X := by simp [altChain, altObj, ha0]
    have hb : (altChain.{u} m).obj b = X := by simp [altChain, altObj, hb0]
    refine ⟨ha, hb, ?_⟩
    have hne : a ≠ b := ne_of_lt hlt
    change eqToHom (show altObj a = X from ha).symm ≫ altMap a b ≫
        eqToHom (show altObj b = X from hb) = WalkingRetract.e
    simp [altMap, ha0, hb0, hne]

/-- The odd vertices `{1, 3, …, 2m - 1}` of `Δ^{2m}`. -/
def oddVertices (m : ℕ) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun a : Fin (2 * m + 1) ↦ a.1 % 2 = 1

private theorem card_oddVertices (m : ℕ) : (oddVertices m).card = m := by
  have hbij : (oddVertices m).card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun a ha ↦ ⟨a.1 / 2, by
        simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have := a.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a ha b hb h
      simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h' : a.1 / 2 = b.1 / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨2 * t.1 + 1, by have := t.2; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simpa using hbij

private theorem altSimplex_mem_retFiltration (m : ℕ) :
    ∀ {d : ℕ} (f : (Δ[2 * m] : SSet.{u}) _⦋d⦌),
      (altSimplex.{u} m).app (op ⦋d⦌) f ∈ (retFiltration.{u} m).obj (op ⦋d⦌) := by
  intro d f h
  have h' : HasIdemChain (altChain.{u} m) (m + 1) := by
    have : (altSimplex.{u} m).app (op ⦋d⦌) f =
        IdemPlus.{u}.map (SSet.stdSimplex.objEquiv f).op (altChain.{u} m) := rfl
    rw [this] at h
    exact hasIdemChain_map _ _ h
  obtain ⟨c, hmono, hX, -⟩ := h'
  have hodd : ∀ t, c t ∈ oddVertices m := fun t ↦ by
    simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht := hX t
    dsimp [altChain, altObj] at ht
    by_cases h0 : (c t).1 % 2 = 0
    · rw [ite_eq_left h0] at ht; exact (X_ne_Y ht.symm).elim
    · omega
  have hcard : (Finset.univ : Finset (Fin (m + 1))).card ≤ (oddVertices m).card :=
    Finset.card_le_card_of_injOn c (fun t _ ↦ hodd t)
      (fun a _ b _ hab ↦ hmono.injective hab)
  rw [Finset.card_fin, card_oddVertices] at hcard
  omega

/-- The alternating simplex factored into `Ret(m)`. -/
noncomputable def altSimplexToStage (m : ℕ) :
    (Δ[2 * m] : SSet.{u}) ⟶ (retFiltration.{u} m : SSet.{u}) :=
  SSet.Subcomplex.lift (altSimplex m) (by
    rintro ⟨⟨d⟩⟩ _ ⟨f, rfl⟩
    exact altSimplex_mem_retFiltration m f)

private theorem altSimplex_mem_prev_iff {m d : ℕ} (hm : 1 ≤ m)
    (f : (Δ[2 * m] : SSet.{u}) _⦋d⦌) :
    (altSimplex.{u} m).app (op ⦋d⦌) f ∈ (retFiltration.{u} (m - 1)).obj (op ⦋d⦌) ↔
      f ∈ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌) := by
  have hm' : m - 1 + 1 = m := by omega
  change (¬ HasIdemChain ((altSimplex.{u} m).app (op ⦋d⦌) f) (m - 1 + 1)) ↔ _
  rw [hm', mem_simplexAvoidingFace_iff]
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    have hhit : ∀ t : Fin m, ∃ v : Fin (d + 1), f v = ⟨2 * t.1 + 1, by omega⟩ := fun t ↦
      hall ⟨2 * t.1 + 1, by omega⟩ (by simp [oddVertices])
    let c : Fin m → Fin (d + 1) := fun t ↦ (hhit t).choose
    have hc : ∀ t, f (c t) = ⟨2 * t.1 + 1, by omega⟩ := fun t ↦ (hhit t).choose_spec
    have hmono : StrictMono c := by
      intro a b hab
      by_contra hle
      push Not at hle
      have hfm := SSet.stdSimplex.monotone_apply f hle
      dsimp only at hfm
      rw [hc a, hc b] at hfm
      change 2 * b.1 + 1 ≤ 2 * a.1 + 1 at hfm
      have : a.1 < b.1 := hab
      omega
    apply hnot
    refine ⟨c, hmono, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [altSimplex_app_obj, hc t]
      dsimp
      simp
    · change isIdempotentArrow (altChain.{u} m) (f (c ⟨t, by omega⟩)) (f (c ⟨t + 1, ht⟩))
        (SSet.stdSimplex.monotone_apply f
          (hmono (show (⟨t, by omega⟩ : Fin m) < ⟨t + 1, ht⟩ by simp [Fin.lt_def])).le)
      rw [altChain_isIdempotentArrow_iff, hc, hc]
      refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
      simp [Fin.lt_def]
  · rintro ⟨a, ha, hmiss⟩ ⟨c, hmono, hX, he⟩
    have hfc_mono : StrictMono (fun t ↦ f (c t)) := by
      intro t₁ t₂ hlt
      have h1 : isIdempotentArrow ((altSimplex.{u} m).app (op ⦋d⦌) f)
          (c t₁) (c ⟨t₁.1 + 1, by omega⟩) (hmono (by simp [Fin.lt_def])).le :=
        he t₁.1 (by omega)
      have h2 := isIdempotentArrow_of_left _ (hmono (by simp [Fin.lt_def])).le
        (hmono.monotone (show (⟨t₁.1 + 1, by omega⟩ : Fin m) ≤ t₂ from hlt)) h1 (hX t₂)
      have h2' : isIdempotentArrow (altChain.{u} m) (f (c t₁)) (f (c t₂))
          (SSet.stdSimplex.monotone_apply f (hmono hlt).le) := h2
      exact ((altChain_isIdempotentArrow_iff _ _ _).1 h2').2.2
    have hfc_odd : ∀ t, f (c t) ∈ oddVertices m := fun t ↦ by
      simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      have ht := hX t
      rw [altSimplex_app_obj] at ht
      by_cases h0 : (f (c t)).1 % 2 = 0
      · rw [ite_eq_left h0] at ht; exact (X_ne_Y ht.symm).elim
      · omega
    have himg : Finset.image (fun t ↦ f (c t)) Finset.univ = oddVertices m := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
        exact hfc_odd t
      · rw [Finset.card_image_of_injective _ hfc_mono.injective, Finset.card_fin, card_oddVertices]
    have ha' : a ∈ Finset.image (fun t ↦ f (c t)) Finset.univ := himg ▸ ha
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 ha'
    exact hmiss (c t) ht

/-! ### Explicit rank formula for the pushout step and `Ret(1) = Ret` -/

section RankFormula
open Classical

/-- The maximum length of an `e`-chain in `s` ending at or before `v`. -/
private noncomputable def idemRank {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    (v : Fin (d + 1)) : ℕ :=
  Nat.findGreatest (HasIdemChainLe s v) (d + 1)

private theorem hasIdemChainLe_idemRank {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    (v : Fin (d + 1)) : HasIdemChainLe s v (idemRank s v) :=
  Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (hasIdemChainLe_zero s v)

private theorem le_idemRank {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v : Fin (d + 1)} {k : ℕ} (h : HasIdemChainLe s v k) : k ≤ idemRank s v :=
  Nat.le_findGreatest (hasIdemChainLe_le_card s h) h

private theorem idemRank_le_of_not {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v : Fin (d + 1)} {m : ℕ} (h : ¬ HasIdemChain s (m + 1)) : idemRank s v ≤ m := by
  by_contra hgt
  push Not at hgt
  apply h
  rw [hasIdemChain_iff_exists_le]
  exact hasIdemChainLe_mono_v s (Fin.le_last v)
    (hasIdemChainLe_mono_k s hgt (hasIdemChainLe_idemRank s v))

private theorem idemRank_mono {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v w : Fin (d + 1)} (hvw : v ≤ w) : idemRank s v ≤ idemRank s w :=
  le_idemRank s (hasIdemChainLe_mono_v s hvw (hasIdemChainLe_idemRank s v))

private theorem idemRank_pos_of_X {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v : Fin (d + 1)} (hv : s.obj v = X) : 1 ≤ idemRank s v :=
  le_idemRank s ⟨fun _ ↦ v, fun a b hab ↦ by omega, fun _ ↦ hv, fun _ ↦ le_rfl,
    fun _ ht ↦ by omega⟩

private theorem idemRank_lt_of_isIdempotentArrow {d : ℕ}
    (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v w : Fin (d + 1)} {hvw : v ≤ w} (h : isIdempotentArrow s v w hvw) :
    idemRank s v < idemRank s w := by
  set r := idemRank s v
  have hrpos : 1 ≤ r := idemRank_pos_of_X s h.1
  obtain ⟨c, hmono, hX, hle, he⟩ := hasIdemChainLe_idemRank s v
  have hlt_w : c ⟨r - 1, by omega⟩ < w :=
    lt_of_le_of_lt (hle _) (lt_of_le_of_ne hvw (isIdempotentArrow_ne s h))
  let c' : Fin (r + 1) → Fin (d + 1) := fun t ↦
    if ht : t.1 < r then c ⟨t.1, ht⟩ else w
  have hc'_mono : StrictMono c' := by
    intro a b hab
    dsimp [c']
    split_ifs with ha hb
    · exact hmono hab
    · exact lt_of_le_of_lt (hmono.monotone (show (⟨a.1, ha⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by
        simp [Fin.le_def]; omega)) hlt_w
    · omega
    · omega
  have hc'_X : ∀ t, s.obj (c' t) = X := fun t ↦ by
    dsimp [c']
    split_ifs with ht
    · exact hX _
    · exact h.2.1
  have hc'_le : ∀ t, c' t ≤ w := fun t ↦ by
    dsimp [c']
    split_ifs with ht
    · exact (hle _).trans hvw
    · exact le_rfl
  have hc'_e : ∀ (t : ℕ) (ht : t + 1 < r + 1),
      isIdempotentArrow s (c' ⟨t, by omega⟩) (c' ⟨t + 1, ht⟩)
        (hc'_mono (show (⟨t, by omega⟩ : Fin (r + 1)) < ⟨t + 1, ht⟩ by simp [Fin.lt_def])).le := by
    intro t ht
    by_cases ht' : t + 1 < r
    · have h1 : c' ⟨t, by omega⟩ = c ⟨t, by omega⟩ := by
        have hlt : t < r := by omega
        simp [c', hlt]
      have h2 : c' ⟨t + 1, ht⟩ = c ⟨t + 1, ht'⟩ := by simp [c', ht']
      exact isIdempotentArrow_congr s h1.symm h2.symm (he t ht')
    · have hteq : t = r - 1 := by omega
      have h1 : c' ⟨t, by omega⟩ = c ⟨r - 1, by omega⟩ := by
        have hlt : t < r := by omega
        simp only [c', hlt, ↓reduceDIte]
        congr 1; exact Fin.ext hteq
      have h2 : c' ⟨t + 1, ht⟩ = w := by simp [c', ht']
      exact isIdempotentArrow_congr s h1.symm h2.symm
        (isIdempotentArrow_of_right s (hle _) hvw (hX _) h)
  exact le_idemRank s ⟨c', hc'_mono, hc'_X, hc'_le, hc'_e⟩

private theorem idemRank_lt_of_Y_X {d : ℕ} (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v w : Fin (d + 1)} (hvw : v ≤ w) (hv : s.obj v = Y) (hw : s.obj w = X) :
    idemRank s v < idemRank s w := by
  by_cases hr0 : idemRank s v = 0
  · rw [hr0]
    exact idemRank_pos_of_X s hw
  · set r := idemRank s v
    obtain ⟨c, hmono, hX, hle, he⟩ := hasIdemChainLe_idemRank s v
    have hlt_v : c ⟨r - 1, by omega⟩ < v :=
      lt_of_le_of_ne (hle _) (fun h ↦ X_ne_Y ((hX _).symm.trans (h ▸ hv)))
    have he_last : isIdempotentArrow s (c ⟨r - 1, by omega⟩) w ((hle _).trans hvw) :=
      isIdempotentArrow_of_Y_between s (hle _) hvw (hX _) hv hw
    let c' : Fin (r + 1) → Fin (d + 1) := fun t ↦
      if ht : t.1 < r then c ⟨t.1, ht⟩ else w
    have hc'_mono : StrictMono c' := by
      intro a b hab
      dsimp [c']
      split_ifs with ha hb
      · exact hmono hab
      · exact lt_of_le_of_lt (hmono.monotone (show (⟨a.1, ha⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ by
          simp [Fin.le_def]; omega)) (lt_of_lt_of_le hlt_v hvw)
      · omega
      · omega
    have hc'_X : ∀ t, s.obj (c' t) = X := fun t ↦ by
      dsimp [c']
      split_ifs with ht
      · exact hX _
      · exact hw
    have hc'_le : ∀ t, c' t ≤ w := fun t ↦ by
      dsimp [c']
      split_ifs with ht
      · exact (hle _).trans hvw
      · exact le_rfl
    have hc'_e : ∀ (t : ℕ) (ht : t + 1 < r + 1),
        isIdempotentArrow s (c' ⟨t, by omega⟩) (c' ⟨t + 1, ht⟩)
          (hc'_mono (show (⟨t, by omega⟩ : Fin (r + 1)) < ⟨t + 1, ht⟩ by simp [Fin.lt_def])).le := by
      intro t ht
      by_cases ht' : t + 1 < r
      · have h1 : c' ⟨t, by omega⟩ = c ⟨t, by omega⟩ := by
          have hlt : t < r := by omega
          simp [c', hlt]
        have h2 : c' ⟨t + 1, ht⟩ = c ⟨t + 1, ht'⟩ := by simp [c', ht']
        exact isIdempotentArrow_congr s h1.symm h2.symm (he t ht')
      · have hteq : t = r - 1 := by omega
        have h1 : c' ⟨t, by omega⟩ = c ⟨r - 1, by omega⟩ := by
          have hlt : t < r := by omega
          simp only [c', hlt, ↓reduceDIte]
          congr 1; exact Fin.ext hteq
        have h2 : c' ⟨t + 1, ht⟩ = w := by simp [c', ht']
        exact isIdempotentArrow_congr s h1.symm h2.symm he_last
    exact le_idemRank s ⟨c', hc'_mono, hc'_X, hc'_le, hc'_e⟩

private theorem idemRank_eq_of_not_isIdempotentArrow {d : ℕ}
    (s : ComposableArrows.{u, 0} WalkingRetract d)
    {v w : Fin (d + 1)} (hvw : v ≤ w) (hv : s.obj v = X) (hw : s.obj w = X)
    (hnot : ¬ isIdempotentArrow s v w hvw) :
    idemRank s v = idemRank s w := by
  apply le_antisymm (idemRank_mono s hvw)
  set r := idemRank s w
  obtain ⟨c, hmono, hX, hle, he⟩ := hasIdemChainLe_idemRank s w
  by_cases hr0 : r = 0
  · omega
  · by_cases hlast : c ⟨r - 1, by omega⟩ ≤ v
    · exact le_idemRank s ⟨c, hmono, hX, fun t ↦
        (hmono.monotone (show t ≤ ⟨r - 1, by omega⟩ by simp [Fin.le_def]; omega)).trans hlast, he⟩
    · push Not at hlast
      have hvw_id : eqToHom hv.symm ≫ s.map (homOfLE hvw) ≫ eqToHom hw = 𝟙 X :=
        (hom_X_X _).resolve_right (fun h ↦ hnot ⟨hv, hw, h⟩)
      have hvc_le : v ≤ c ⟨r - 1, by omega⟩ := le_of_lt hlast
      have hcw_le : c ⟨r - 1, by omega⟩ ≤ w := hle _
      have hvc_id : eqToHom hv.symm ≫ s.map (homOfLE hvc_le) ≫ eqToHom (hX ⟨r - 1, by omega⟩) = 𝟙 X := by
        rcases hom_X_X (eqToHom hv.symm ≫ s.map (homOfLE hvc_le) ≫ eqToHom (hX ⟨r - 1, by omega⟩)) with h | h
        · exact h
        · exact (hnot (isIdempotentArrow_of_left s hvc_le hcw_le ⟨hv, hX _, h⟩ hw)).elim
      by_cases hr1 : r = 1
      · rw [hr1]
        exact idemRank_pos_of_X s hv
      · have hprev_lt : c ⟨r - 2, by omega⟩ < v := by
          by_contra hge
          push Not at hge
          have he_last : isIdempotentArrow s (c ⟨r - 2, by omega⟩) (c ⟨r - 1, by omega⟩)
              (hmono (show (⟨r - 2, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by
                simp [Fin.lt_def]; omega)).le :=
            isIdempotentArrow_congr s rfl (by congr 1; apply Fin.ext; dsimp; omega)
              (he (r - 2) (by omega))
          exact hnot (isIdempotentArrow_of_left s
            (hge.trans (hmono (show (⟨r - 2, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by
              simp [Fin.lt_def]; omega)).le)
            hcw_le (isIdempotentArrow_of_right s hge _ hv he_last) hw)
        let c' : Fin r → Fin (d + 1) := fun t ↦
          if ht : t.1 < r - 1 then c ⟨t.1, by omega⟩ else v
        have hc'_mono : StrictMono c' := by
          intro a b hab
          have ha2 : a.1 < r := a.2
          have hb2 : b.1 < r := b.2
          have hab' : a.1 < b.1 := hab
          dsimp [c']
          split_ifs with ha hb
          · exact hmono hab
          · exact lt_of_le_of_lt (hmono.monotone (show (⟨a.1, by omega⟩ : Fin r) ≤ ⟨r - 2, by omega⟩ by
              simp [Fin.le_def]; omega)) hprev_lt
          · omega
          · omega
        have hc'_X : ∀ t, s.obj (c' t) = X := fun t ↦ by
          dsimp [c']
          split_ifs with ht
          · exact hX _
          · exact hv
        have hc'_le : ∀ t, c' t ≤ v := fun t ↦ by
          dsimp [c']
          split_ifs with ht
          · exact (hmono.monotone (show (⟨t.1, by omega⟩ : Fin r) ≤ ⟨r - 2, by omega⟩ by
              simp [Fin.le_def]; omega)).trans (le_of_lt hprev_lt)
          · exact le_rfl
        have hc'_e : ∀ (t : ℕ) (ht : t + 1 < r),
            isIdempotentArrow s (c' ⟨t, by omega⟩) (c' ⟨t + 1, ht⟩)
              (hc'_mono (show (⟨t, by omega⟩ : Fin r) < ⟨t + 1, ht⟩ by simp [Fin.lt_def])).le := by
          intro t ht
          by_cases ht' : t + 1 < r - 1
          · have h1 : c' ⟨t, by omega⟩ = c ⟨t, by omega⟩ := by
              have hlt : t < r - 1 := by omega
              simp [c', hlt]
            have h2 : c' ⟨t + 1, ht⟩ = c ⟨t + 1, by omega⟩ := by simp [c', ht']
            exact isIdempotentArrow_congr s h1.symm h2.symm (he t ht)
          · have hteq : t = r - 2 := by omega
            have h1 : c' ⟨t, by omega⟩ = c ⟨r - 2, by omega⟩ := by
              have hlt : t < r - 1 := by omega
              simp only [c', hlt, ↓reduceDIte]
              congr 1; exact Fin.ext hteq
            have h2 : c' ⟨t + 1, ht⟩ = v := by simp [c', ht']
            have he_last : isIdempotentArrow s (c ⟨r - 2, by omega⟩) (c ⟨r - 1, by omega⟩)
                (hmono (show (⟨r - 2, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by
                  simp [Fin.lt_def]; omega)).le :=
              isIdempotentArrow_congr s rfl (by congr 1; apply Fin.ext; dsimp; omega)
                (he (r - 2) (by omega))
            obtain ⟨ha, hb, hmap⟩ := he_last
            refine isIdempotentArrow_congr s (hab := le_of_lt hprev_lt) h1.symm h2.symm ⟨ha, hv, ?_⟩
            have hfac : homOfLE (le_of_lt hprev_lt |>.trans hvc_le) =
                homOfLE (le_of_lt hprev_lt) ≫ homOfLE hvc_le := Subsingleton.elim _ _
            have hcomp :
                (eqToHom ha.symm ≫ s.map (homOfLE (le_of_lt hprev_lt)) ≫ eqToHom hv) ≫
                  (eqToHom hv.symm ≫ s.map (homOfLE hvc_le) ≫ eqToHom hb) =
                eqToHom ha.symm ≫ s.map (homOfLE (le_of_lt hprev_lt |>.trans hvc_le)) ≫ eqToHom hb := by
              rw [hfac, s.map_comp]; simp
            have hvc_id' : eqToHom hv.symm ≫ s.map (homOfLE hvc_le) ≫ eqToHom hb = 𝟙 X := hvc_id
            rw [hvc_id', Category.comp_id] at hcomp
            exact hcomp.trans hmap
        exact le_idemRank s ⟨c', hc'_mono, hc'_X, hc'_le, hc'_e⟩

/-- The canonical lift of any `d`-simplex `s ∈ Ret(m)` to `Δ^{2m}` along `τₘ`. -/
private noncomputable def liftToAltSimplex {m d : ℕ}
    (s : ComposableArrows.{u, 0} WalkingRetract d) (hs : s ∈ (retFiltration.{u} m).obj (op ⦋d⦌)) :
    (Δ[2 * m] : SSet.{u}) _⦋d⦌ :=
  SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun v ↦
        ⟨if s.obj v = Y then 2 * idemRank s v else 2 * idemRank s v - 1, by
          have hle : idemRank s v ≤ m := idemRank_le_of_not s hs
          change _ < 2 * m + 1
          split_ifs <;> omega⟩,
        fun v w hvw ↦ by
          change (if s.obj v = Y then 2 * idemRank s v else 2 * idemRank s v - 1) ≤
            (if s.obj w = Y then 2 * idemRank s w else 2 * idemRank s w - 1)
          have hrm := idemRank_mono s hvw
          rcases eq_X_or_eq_Y (s.obj v) with hv | hv <;>
            rcases eq_X_or_eq_Y (s.obj w) with hw | hw
          · simp only [hv, hw, X_ne_Y, ↓reduceIte]; omega
          · simp only [hv, hw, X_ne_Y, ↓reduceIte]; omega
          · have hlt := idemRank_lt_of_Y_X s hvw hv hw
            simp only [hv, hw, X_ne_Y, ↓reduceIte]; omega
          · simp only [hv, hw, ↓reduceIte]; omega⟩)

private theorem altSimplex_liftToAltSimplex {m d : ℕ}
    (s : ComposableArrows.{u, 0} WalkingRetract d) (hs : s ∈ (retFiltration.{u} m).obj (op ⦋d⦌)) :
    (altSimplex.{u} m).app (op ⦋d⦌) (liftToAltSimplex s hs) = s := by
  set f := liftToAltSimplex s hs
  have hf_val (v : Fin (d + 1)) :
      (f v).1 = if s.obj v = Y then 2 * idemRank s v else 2 * idemRank s v - 1 := rfl
  have hobj : ∀ v : Fin (d + 1), ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v = s.obj v := by
    intro v
    rw [altSimplex_app_obj, hf_val]
    rcases eq_X_or_eq_Y (s.obj v) with hv | hv
    · have hpos := idemRank_pos_of_X s hv
      simp only [hv, X_ne_Y, ↓reduceIte]
      have hodd : (2 * idemRank s v - 1) % 2 ≠ 0 := by omega
      simp [hodd]
    · simp [hv]
  refine CategoryTheory.Functor.ext hobj ?_
  intro v w g
  have hvw : v ≤ w := leOfHom g
  have hg : g = homOfLE hvw := Subsingleton.elim _ _
  subst hg
  rcases eq_X_or_eq_Y (s.obj v) with hv | hv <;> rcases eq_X_or_eq_Y (s.obj w) with hw | hw
  · -- X → X
    have hfv : (f v).1 = 2 * idemRank s v - 1 := by simp [hf_val, hv, X_ne_Y]
    have hfw : (f w).1 = 2 * idemRank s w - 1 := by simp [hf_val, hw, X_ne_Y]
    have hposv := idemRank_pos_of_X s hv
    have hposw := idemRank_pos_of_X s hw
    have ha : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v = X := (hobj v).trans hv
    have hb : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj w = X := (hobj w).trans hw
    have hgoal_iff :
        ((altSimplex.{u} m).app (op ⦋d⦌) f).map (homOfLE hvw) =
          eqToHom (hobj v) ≫ s.map (homOfLE hvw) ≫ eqToHom (hobj w).symm ↔
        (eqToHom ha.symm ≫ ((altSimplex.{u} m).app (op ⦋d⦌) f).map (homOfLE hvw) ≫ eqToHom hb =
          eqToHom hv.symm ≫ s.map (homOfLE hvw) ≫ eqToHom hw) := by
      constructor
      · intro h; rw [h]; simp
      · intro h
        calc
          ((altSimplex.{u} m).app (op ⦋d⦌) f).map (homOfLE hvw)
            = eqToHom ha ≫ (eqToHom ha.symm ≫ ((altSimplex.{u} m).app (op ⦋d⦌) f).map (homOfLE hvw) ≫ eqToHom hb) ≫ eqToHom hb.symm := by simp
          _ = eqToHom ha ≫ (eqToHom hv.symm ≫ s.map (homOfLE hvw) ≫ eqToHom hw) ≫ eqToHom hb.symm := by rw [h]
          _ = eqToHom (hobj v) ≫ s.map (homOfLE hvw) ≫ eqToHom (hobj w).symm := by simp
    rw [hgoal_iff]
    by_cases he : isIdempotentArrow s v w hvw
    · have hlt := idemRank_lt_of_isIdempotentArrow s he
      have hflt : f v < f w := by simp only [Fin.lt_def, hfv, hfw]; omega
      have h1 : isIdempotentArrow ((altSimplex.{u} m).app (op ⦋d⦌) f) v w hvw := by
        change isIdempotentArrow (altChain.{u} m) (f v) (f w) (SSet.stdSimplex.monotone_apply f hvw)
        rw [altChain_isIdempotentArrow_iff]
        exact ⟨by omega, by omega, hflt⟩
      exact h1.2.2.trans he.2.2.symm
    · have heq := idemRank_eq_of_not_isIdempotentArrow s hvw hv hw he
      have hfeq : f v = f w := Fin.ext (by omega)
      have h1 : ¬ isIdempotentArrow ((altSimplex.{u} m).app (op ⦋d⦌) f) v w hvw := by
        change ¬ isIdempotentArrow (altChain.{u} m) (f v) (f w) (SSet.stdSimplex.monotone_apply f hvw)
        rw [altChain_isIdempotentArrow_iff, hfeq]
        exact fun h ↦ lt_irrefl _ h.2.2
      have hL : eqToHom ha.symm ≫ ((altSimplex.{u} m).app (op ⦋d⦌) f).map (homOfLE hvw) ≫ eqToHom hb = 𝟙 X :=
        (hom_X_X _).resolve_right (fun h ↦ h1 ⟨ha, hb, h⟩)
      have hR : eqToHom hv.symm ≫ s.map (homOfLE hvw) ≫ eqToHom hw = 𝟙 X :=
        (hom_X_X _).resolve_right (fun h ↦ he ⟨hv, hw, h⟩)
      exact hL.trans hR.symm
  · -- X → Y: hom set is a singleton
    have ha : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v = X := (hobj v).trans hv
    have hb : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj w = Y := (hobj w).trans hw
    have : Subsingleton (((altSimplex.{u} m).app (op ⦋d⦌) f).obj v ⟶
        ((altSimplex.{u} m).app (op ⦋d⦌) f).obj w) := by
      rw [ha, hb]; exact ⟨fun a b ↦ (hom_X_Y a).trans (hom_X_Y b).symm⟩
    exact Subsingleton.elim _ _
  · -- Y → X: hom set is a singleton
    have ha : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v = Y := (hobj v).trans hv
    have : Subsingleton (((altSimplex.{u} m).app (op ⦋d⦌) f).obj v ⟶
        ((altSimplex.{u} m).app (op ⦋d⦌) f).obj w) := by
      rw [ha]; infer_instance
    exact Subsingleton.elim _ _
  · -- Y → Y: hom set is a singleton
    have ha : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v = Y := (hobj v).trans hv
    have : Subsingleton (((altSimplex.{u} m).app (op ⦋d⦌) f).obj v ⟶
        ((altSimplex.{u} m).app (op ⦋d⦌) f).obj w) := by
      rw [ha]; infer_instance
    exact Subsingleton.elim _ _

/-- `Ret(1) = Ret` (proof of HTT Proposition 4.4.5.6). -/
theorem retFiltration_one_eq_ret : retFiltration.{u} 1 = Ret.{u} := by
  have halt1 : altSimplex.{u} 1 = retractSimplex.{u} := by
    apply SSet.yonedaEquiv.injective
    simp only [altSimplex, retractSimplex]
    refine CategoryTheory.Functor.ext (fun j ↦ by fin_cases j <;> rfl) ?_
    intro a b g
    have hab : a ≤ b := leOfHom g
    have hg : g = homOfLE hab := Subsingleton.elim _ _
    subst hg
    fin_cases a <;> fin_cases b
    all_goals rfl
  ext ⟨⟨d⟩⟩ s
  constructor
  · intro hs
    exact ⟨liftToAltSimplex s hs, by
      rw [← halt1]
      exact altSimplex_liftToAltSimplex s hs⟩
  · rintro ⟨f, rfl⟩
    rw [← halt1]
    exact altSimplex_mem_retFiltration 1 f

private theorem idemRank_altSimplex_of_not_mem {m d : ℕ}
    (f : (Δ[2 * m] : SSet.{u}) _⦋d⦌)
    (hf : f ∉ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌))
    (v : Fin (d + 1)) :
    idemRank ((altSimplex.{u} m).app (op ⦋d⦌) f) v = ((f v).1 + 1) / 2 := by
  rw [mem_simplexAvoidingFace_iff] at hf
  push Not at hf
  apply le_antisymm
  · set k := idemRank ((altSimplex.{u} m).app (op ⦋d⦌) f) v
    obtain ⟨c, hmono, hX, hle, he⟩ :=
      hasIdemChainLe_idemRank ((altSimplex.{u} m).app (op ⦋d⦌) f) v
    have hfc_mono : StrictMono (fun t ↦ f (c t)) := by
      intro t₁ t₂ hlt
      have h1 := he t₁.1 (by omega)
      have h2 := isIdempotentArrow_of_left _ (hmono (by simp [Fin.lt_def])).le
        (hmono.monotone (show (⟨t₁.1 + 1, by omega⟩ : Fin k) ≤ t₂ from hlt)) h1 (hX t₂)
      have h2' : isIdempotentArrow (altChain.{u} m) (f (c t₁)) (f (c t₂))
          (SSet.stdSimplex.monotone_apply f (hmono hlt).le) := h2
      exact ((altChain_isIdempotentArrow_iff _ _ _).1 h2').2.2
    have hfc_odd (t : Fin k) : (f (c t)).1 % 2 = 1 := by
      have ht := hX t
      rw [altSimplex_app_obj] at ht
      by_cases h0 : (f (c t)).1 % 2 = 0
      · rw [ite_eq_left h0] at ht; exact (X_ne_Y ht.symm).elim
      · omega
    have hfc_mem : ∀ t : Fin k, (f (c t)).1 / 2 < ((f v).1 + 1) / 2 := fun t ↦ by
      have hodd := hfc_odd t
      have hle' : (f (c t)).1 ≤ (f v).1 := SSet.stdSimplex.monotone_apply f (hle t)
      omega
    have hinj : Function.Injective (fun t : Fin k ↦ (⟨(f (c t)).1 / 2, hfc_mem t⟩ : Fin (((f v).1 + 1) / 2))) := by
      intro a b hab
      have hdiv : (f (c a)).1 / 2 = (f (c b)).1 / 2 := congrArg Fin.val hab
      have hha := hfc_odd a
      have hhb := hfc_odd b
      exact hfc_mono.injective (Fin.ext (by omega))
    simpa using Fintype.card_le_of_injective _ hinj
  · set q := ((f v).1 + 1) / 2
    have hhit : ∀ t : Fin q, ∃ u : Fin (d + 1), f u = ⟨2 * t.1 + 1, by omega⟩ := fun t ↦
      hf ⟨2 * t.1 + 1, by omega⟩ (by simp [oddVertices])
    let c : Fin q → Fin (d + 1) := fun t ↦
      if h : f v = ⟨2 * t.1 + 1, by omega⟩ then v else (hhit t).choose
    have hc : ∀ t : Fin q, f (c t) = ⟨2 * t.1 + 1, by omega⟩ := fun t ↦ by
      dsimp [c]
      split_ifs with h
      · exact h
      · exact (hhit t).choose_spec
    have hc_le : ∀ t : Fin q, c t ≤ v := fun t ↦ by
      dsimp [c]
      split_ifs with h
      · exact le_rfl
      · by_contra hgt
        push Not at hgt
        have hfm := SSet.stdSimplex.monotone_apply f (le_of_lt hgt)
        dsimp only at hfm
        rw [(hhit t).choose_spec] at hfm
        have h1 : (f v).1 ≤ 2 * t.1 + 1 := hfm
        have h2 : 2 * t.1 + 1 ≤ (f v).1 := by omega
        exact h (Fin.ext (le_antisymm h1 h2))
    have hc_mono : StrictMono c := by
      intro a b hab
      by_contra hle
      push Not at hle
      have hfm := SSet.stdSimplex.monotone_apply f hle
      dsimp only at hfm
      rw [hc a, hc b] at hfm
      change 2 * b.1 + 1 ≤ 2 * a.1 + 1 at hfm
      have : a.1 < b.1 := hab
      omega
    exact le_idemRank _ ⟨c, hc_mono, fun t ↦ by
        rw [altSimplex_app_obj, hc t]
        dsimp
        have : (2 * t.1 + 1) % 2 ≠ 0 := by omega
        simp,
      hc_le, fun t ht ↦ by
        change isIdempotentArrow (altChain.{u} m) (f (c ⟨t, by omega⟩)) (f (c ⟨t + 1, ht⟩))
          (SSet.stdSimplex.monotone_apply f
            (hc_mono (show (⟨t, by omega⟩ : Fin q) < ⟨t + 1, ht⟩ by simp [Fin.lt_def])).le)
        rw [altChain_isIdempotentArrow_iff, hc, hc]
        exact ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.lt_def]⟩⟩

private theorem altSimplex_injective_outside {m d : ℕ}
    {f g : (Δ[2 * m] : SSet.{u}) _⦋d⦌}
    (hf : f ∉ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌))
    (hg : g ∉ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌))
    (heq : (altSimplex.{u} m).app (op ⦋d⦌) f = (altSimplex.{u} m).app (op ⦋d⦌) g) : f = g := by
  apply SSet.stdSimplex.ext
  intro v
  have hr : ((f v).1 + 1) / 2 = ((g v).1 + 1) / 2 := by
    rw [← idemRank_altSimplex_of_not_mem f hf v, ← idemRank_altSimplex_of_not_mem g hg v, heq]
  have hobj : ((altSimplex.{u} m).app (op ⦋d⦌) f).obj v =
      ((altSimplex.{u} m).app (op ⦋d⦌) g).obj v :=
    congrArg (fun s : ComposableArrows.{u, 0} WalkingRetract d ↦ s.obj v) heq
  rw [altSimplex_app_obj, altSimplex_app_obj] at hobj
  apply Fin.ext
  by_cases h1 : (f v).1 % 2 = 0 <;> by_cases h2 : (g v).1 % 2 = 0
  · omega
  · simp [h1, h2, X_ne_Y.symm] at hobj
  · simp [h1, h2, X_ne_Y] at hobj
  · omega

end RankFormula

/-- The restriction of `τₘ` to `simplexAvoidingFace (oddVertices m)` lands in `Ret(m - 1)`. -/
noncomputable def altSimplexBoundaryToPrev {m : ℕ} (hm : 1 ≤ m) :
    (simplexAvoidingFace.{u} (oddVertices m) : SSet.{u}) ⟶
      (retFiltration.{u} (m - 1) : SSet.{u}) :=
  SSet.Subcomplex.lift ((simplexAvoidingFace.{u} (oddVertices m)).ι ≫ altSimplex m) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨f, hf⟩, rfl⟩
    exact (altSimplex_mem_prev_iff hm f).2 hf)

/-- Each filtration step `Ret(m - 1) ⊆ Ret(m)` (`m ≥ 1`) is a pushout of the subcomplex
inclusion `simplexAvoidingFace (oddVertices m) ⊆ Δ^{2m}` along `τₘ`
(proof of HTT Proposition 4.4.5.6). -/
theorem isPushout_retFiltration_step {m : ℕ} (hm : 1 ≤ m) :
    IsPushout (altSimplexBoundaryToPrev.{u} hm)
      (simplexAvoidingFace.{u} (oddVertices m)).ι
      (SSet.Subcomplex.homOfLE (retFiltration_mono (Nat.sub_le m 1)))
      (altSimplexToStage.{u} m) where
  w := by
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    ext ⟨f, hf⟩
    rfl
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨d⟩⟩ ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    have hpb : IsPullback
        ((altSimplexBoundaryToPrev.{u} hm).app (op ⦋d⦌))
        ((simplexAvoidingFace.{u} (oddVertices m)).ι.app (op ⦋d⦌))
        ((SSet.Subcomplex.homOfLE (retFiltration_mono (Nat.sub_le m 1))).app (op ⦋d⦌))
        ((altSimplexToStage.{u} m).app (op ⦋d⦌)) := by
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨f, hf⟩; rfl
      · rintro ⟨f, hf⟩ ⟨g, hg⟩ ⟨-, h⟩
        exact Subtype.ext h
      · intro ⟨s, hs⟩ f h
        have hf : f ∈ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌) := by
          rw [← altSimplex_mem_prev_iff hm]
          have hv : s = (altSimplex.{u} m).app (op ⦋d⦌) f := congrArg Subtype.val h
          exact hv ▸ hs
        exact ⟨⟨f, hf⟩, Subtype.ext (congrArg Subtype.val h).symm, rfl⟩
    have hrange :
        Set.range ((SSet.Subcomplex.homOfLE (retFiltration_mono (Nat.sub_le m 1))).app (op ⦋d⦌)) ⊔
          Set.range ((altSimplexToStage.{u} m).app (op ⦋d⦌)) = Set.univ := by
      ext ⟨s, hs⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      right
      exact ⟨liftToAltSimplex s hs, Subtype.ext (altSimplex_liftToAltSimplex s hs)⟩
    have hmono : Mono (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋d⦌)).map
        (SSet.Subcomplex.homOfLE (retFiltration_mono (Nat.sub_le m 1)))) := by
      rw [mono_iff_injective]
      intro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ h
      have h' : s₁ = s₂ := congrArg Subtype.val
        (show (⟨s₁, retFiltration_mono (Nat.sub_le m 1) _ h₁⟩ :
          (retFiltration.{u} m).obj (op ⦋d⦌)) =
          ⟨s₂, retFiltration_mono (Nat.sub_le m 1) _ h₂⟩ from h)
      exact Subtype.ext h'
    refine Types.isPushout_of_isPullback_of_mono' hpb hrange ?_
    intro f g hf hg h
    have hf' : f ∉ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌) :=
      fun hm' ↦ hf ⟨⟨f, hm'⟩, rfl⟩
    have hg' : g ∉ (simplexAvoidingFace.{u} (oddVertices m)).obj (op ⦋d⦌) :=
      fun hm' ↦ hg ⟨⟨g, hm'⟩, rfl⟩
    exact altSimplex_injective_outside hf' hg' (congrArg Subtype.val h))⟩

/-- Each filtration step `Ret(m) ⊆ Ret(m + 1)` (`m ≥ 1`) is inner anodyne. -/
theorem innerAnodyneExtensions_retFiltration_step (m : ℕ) (hm : 1 ≤ m) :
    SSet.innerAnodyneExtensions
      (SSet.Subcomplex.homOfLE (retFiltration_mono.{u} (Nat.le_succ m))) := by
  have hi : (⟨1, by omega⟩ : Fin (2 * (m + 1) + 1)) < ⟨2, by omega⟩ := by simp [Fin.lt_def]
  have hk : (⟨2, by omega⟩ : Fin (2 * (m + 1) + 1)) < ⟨3, by omega⟩ := by simp [Fin.lt_def]
  have h1 : (⟨1, by omega⟩ : Fin (2 * (m + 1) + 1)) ∈ oddVertices (m + 1) := by
    simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have h3 : (⟨3, by omega⟩ : Fin (2 * (m + 1) + 1)) ∈ oddVertices (m + 1) := by
    simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : (⟨2, by omega⟩ : Fin (2 * (m + 1) + 1)) ∉ oddVertices (m + 1) := by
    simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have htop := innerAnodyneExtensions_simplexAvoidingFace.{u} (oddVertices (m + 1)) hi hk h1 h3 h2
  exact SSet.innerAnodyneExtensions.of_isPushout
    (isPushout_retFiltration_step (m := m + 1) (by omega)) htop

/-- Every simplex of `Idem⁺` lies in `Ret(m)` for sufficiently large `m`. -/
theorem iSup_retFiltration_eq_top : ⨆ n : ℕ, retFiltration.{u} (n + 1) = ⊤ := by
  ext ⟨⟨d⟩⟩ s
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
  let s' : ComposableArrows.{u, 0} WalkingRetract d := s
  refine ⟨d + 1, fun h ↦ ?_⟩
  change HasIdemChain s' (d + 1 + 1 + 1) at h
  rw [hasIdemChain_iff_exists_le] at h
  have hcard := hasIdemChainLe_le_card s' h
  omega

/-- **HTT Proposition 4.4.5.6.** The inclusion `Ret ⊆ Idem⁺` is an inner anodyne map of
simplicial sets. -/
theorem innerAnodyneExtensions_ret : SSet.innerAnodyneExtensions Ret.{u}.ι := by
  let : SSet.innerAnodyneExtensions.IsStableUnderTransfiniteCompositionOfShape ℕ := by
    rw [SSet.innerAnodyneExtensions_eq_llp_rlp]
    infer_instance
  let U : ℕ →o IdemPlus.{u}.Subcomplex :=
    ⟨fun n ↦ retFiltration (n + 1), fun _ _ h ↦ retFiltration_mono (Nat.add_le_add_right h 1)⟩
  exact Subcomplex.ι_mem_of_iSup_eq_top SSet.innerAnodyneExtensions U
    (fun n ↦ innerAnodyneExtensions_retFiltration_step (n + 1) (Nat.succ_pos n))
    retFiltration_one_eq_ret iSup_retFiltration_eq_top

/-! ### HTT Corollary 4.4.5.7: trivial fibration `Fun(Idem⁺, C) ⟶ Fun(Ret, C)` -/

/-- **HTT Corollary 4.4.5.7.** For any quasicategory `C`, the restriction map
`Fun(Idem⁺, C) ⟶ Fun(Ret, C)` from strong retraction diagrams to weak retraction diagrams is
a trivial Kan fibration (has the right lifting property with respect to all monomorphisms). -/
theorem rlp_monomorphisms_strongRetractionToWeakRetraction (C : SSet.{u}) [C.Quasicategory] :
    (monomorphisms SSet.{u}).rlp (strongRetractionToWeakRetraction C) :=
  innerAnodyneExtensions_ret.rlp_pre

/-- **HTT Corollary 4.4.5.7 (second sentence).** Every weak retraction diagram `Ret ⟶ C` in a
quasicategory `C` extends to a strong retraction diagram `Idem⁺ ⟶ C`. -/
theorem exists_strongRetractionDiagram_extending {C : SSet.{u}} [C.Quasicategory]
    (f : WeakRetractionDiagram C) :
    ∃ g : StrongRetractionDiagram C, Ret.{u}.ι ≫ g = f := by
  have hrlp : HasLiftingProperty Ret.{u}.ι (terminal.from C) := by
    have hinner : SSet.innerAnodyneExtensions.rlp (terminal.from C) := by
      rw [SSet.innerAnodyneExtensions_eq_llp_rlp, MorphismProperty.rlp_llp_rlp]
      exact SSet.mem_innerFibrations (terminal.from C)
    exact hinner Ret.{u}.ι innerAnodyneExtensions_ret
  have hsq : CommSq f Ret.{u}.ι (terminal.from C) (terminal.from IdemPlus.{u}) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨hsq.lift, hsq.fac_left⟩

end HigherToposTheory
