module

public import HigherToposTheory.Chapter1.HomogeneousBarCover
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

/-!
# The standard simplicial cover of a group nerve

The Book's cover classified by the identity of `BG G` is the nerve of the
indiscrete groupoid on `G`. The comparison uses the label of the initial
vertex and the transport already built into `simplicialCover`. This gives the
standard-cover input to the Wall converse in
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse hasSimplicialHomotopyInverse_of_rlp_monomorphisms)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.simplicialCover

variable {G : Type u} [Group G]

private lemma liftAt_zero_apply {n : ℕ} (σ : (BG G) _⦋n⦌) (x : G) (i : Fin (n + 1)) :
    HomogeneousBar.liftAt σ 0 x i = x * (simplexOriginEdge (𝟙 (BG G)) σ i)⁻¹ := by
  have h : HomogeneousBar.fromZero (0 : Fin (n + 1)) = 𝟙 _ := Subsingleton.elim _ _
  change x * ((σ.map (HomogeneousBar.fromZero 0) : G)⁻¹)⁻¹ *
    (σ.map (HomogeneousBar.fromZero i) : G)⁻¹ = _
  rw [h, σ.map_id]
  change x * ((1 : G)⁻¹)⁻¹ * (simplexOriginEdge (𝟙 (BG G)) σ i)⁻¹ = _
  simp

/-- The standard cover of the original group nerve is the nerve of the indiscrete
groupoid on the elements of the group. -/
def standardIsoNerveCodiscrete (G : Type u) [Group G] :
    simplicialCover (𝟙 (BG G)) ≅ nerve (Codiscrete G) :=
  NatIso.ofComponents (fun d ↦
    (((Equiv.prodComm _ _).trans (HomogeneousBar.pointedEquiv G (n := d.unop.len) 0).symm).trans
      Codiscrete.equivFun.symm).toIso) (by
    intro d e θ
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, x⟩
    apply Codiscrete.equivFun.injective
    change HomogeneousBar.liftAt ((BG G).map θ σ) 0
        (x * (simplexOriginEdge (𝟙 (BG G)) σ (θ.unop.toOrderHom 0))⁻¹) =
      HomogeneousBar.liftAt σ 0 x ∘ θ.unop.toOrderHom
    let y := HomogeneousBar.liftAt σ 0 x
    have h := HomogeneousBar.liftAt_naturality θ.unop (HomogeneousBar.simplex y) 0
      (y (θ.unop.toOrderHom 0))
    rw [HomogeneousBar.liftAt_simplex] at h
    exact (congrArg₂
      (fun (t : (BG G).obj d) (a : G) ↦ HomogeneousBar.liftAt ((BG G).map θ t) 0 a)
      (HomogeneousBar.simplex_liftAt σ 0 x)
      (liftAt_zero_apply σ x (θ.unop.toOrderHom 0))).symm.trans h)

/-- Transport along the edge from vertex zero gives every vertex label of the comparison. -/
theorem standardIsoNerveCodiscrete_obj {n : ℕ} (σ : (BG G) _⦋n⦌)
    (x : G) (i : Fin (n + 1)) :
    (((standardIsoNerveCodiscrete G).hom.app (op ⦋n⦌) (σ, x)).obj i).as =
      x * (simplexOriginEdge (𝟙 (BG G)) σ i)⁻¹ :=
  liftAt_zero_apply σ x i

/-- The functor to the one-object category determined by differences of the vertex labels. -/
def standardCoverFunctor (G : Type u) [Group G] : Codiscrete G ⥤ SingleObj G :=
  SingleObj.differenceFunctor (fun x : Codiscrete G ↦ x.as⁻¹)

/-- The arrow from `x` to `y` projects to the increment `y⁻¹ * x`. -/
theorem standardCoverFunctor_map {x y : Codiscrete G} (f : x ⟶ y) :
    (standardCoverFunctor G).map f = y.as⁻¹ * x.as := by
  simp [standardCoverFunctor]

/-- The simplicial map induced by the increment functor. The two categories have
different hom universes, so its action is given by postcomposition in each degree. -/
def standardNerveProjection (G : Type u) [Group G] : nerve (Codiscrete G) ⟶ BG G where
  app _ := TypeCat.ofHom fun σ ↦ σ ⋙ standardCoverFunctor G
  naturality _ _ _ := rfl

/-- The original projection forgets the chosen lift of the initial vertex. -/
@[expose] def standardProjection (G : Type u) [Group G] :
    simplicialCover (𝟙 (BG G)) ⟶ BG G where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

/-- The nerve of the increment functor recovers the original cover projection. -/
theorem standardIsoNerveCodiscrete_comp_standardNerveProjection :
    (standardIsoNerveCodiscrete G).hom ≫ standardNerveProjection G =
      standardProjection G := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro p
  change HomogeneousBar.simplex (HomogeneousBar.liftAt p.1 0 p.2) = p.1
  exact HomogeneousBar.simplex_liftAt ..

/-- The original deck action is induced by left multiplication on the objects of the
indiscrete groupoid. -/
theorem mulLeft_comp_standardIsoNerveCodiscrete (g : G) :
    mulLeft (𝟙 (BG G)) g ≫ (standardIsoNerveCodiscrete G).hom =
      (standardIsoNerveCodiscrete G).hom ≫ nerveMap (Codiscrete.functorOfFun (g * ·)) := by
  ext d ⟨σ, x⟩ i
  change HomogeneousBar.liftAt σ 0 (g * x) i = g * HomogeneousBar.liftAt σ 0 x i
  rw [liftAt_zero_apply, liftAt_zero_apply, mul_assoc]

/-- The terminal map of the standard cover lifts against all monomorphisms. -/
theorem standardTerminal_rlp (G : Type u) [Group G] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from (simplicialCover (𝟙 (BG G)))) := by
  let : Nonempty G := ⟨1⟩
  let e := standardIsoNerveCodiscrete G
  rw [show terminal.from (simplicialCover (𝟙 (BG G))) =
    e.hom ≫ terminal.from (nerve (Codiscrete G)) from terminal.hom_ext _ _]
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
    (MorphismProperty.rlp_of_isIso _ _) (SSet.rlp_terminal_from_nerveCodiscrete G)

/-- The standard cover is a Kan complex. -/
instance standardKanComplex (G : Type u) [Group G] : (simplicialCover (𝟙 (BG G))).KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (standardTerminal_rlp G)))

/-- The standard cover of the original group nerve is simplicially contractible. -/
theorem standardContractible (G : Type u) [Group G] :
    HasSimplicialHomotopyInverse (terminal.from (simplicialCover (𝟙 (BG G)))) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (standardTerminal_rlp G)

end HigherToposTheory.simplicialCover
