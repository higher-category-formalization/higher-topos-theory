module

import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter1.RealizedAdditiveCircle
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SingularCoveringLifts
import HigherToposTheory.Chapter5.ConnectedWallFiniteStageInduction
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid
import LeanFormalizations.Quasicategories.KanReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# Moving witnesses for the connected Wall finite-stage induction driver

1. **Nontrivial fundamental group (`G = Multiplicative ℤ`)**: constructs the classifying
   map `simplicialCircle ⟶ BG (Multiplicative ℤ)` from the finite one-edge simplicial
   circle to the classifying Kan complex `BG (Multiplicative ℤ)`, proves unconditionally
   that it induces a based `End`-map bijection on `SSet.FundamentalGroupoid`, and builds
   the concrete `ConnectedWallStage (𝟙 (BG (Multiplicative ℤ))) 1` together with
   universal-cover disk-class surjectivity in degree `2`, homotopy transport, and the
   group-ring relative attachment basis bridge.
2. **Nonconstant Kan-interval end-to-end witness (`G = PUnit`)**: applies the initial
   stage, induction driver, universal-cover homological Whitehead closure, and
   unconditional trivial-group descent to the nonconstant anodyne inclusion
   `Δ[1] ⟶ kanReplacement.obj Δ[1]`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.ConnectedWallInduction
open HigherToposTheory.RelativeDiskAttachment HigherToposTheory.WallBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.ConnectedWallFiniteStageInduction

noncomputable section

/-! ### Example 1: Nontrivial fundamental group `G = Multiplicative ℤ` on `simplicialCircle` -/

private abbrev ZMul : Type 0 := Multiplicative ℤ

private abbrev bgZ : SSet.{0} := BG ZMul

private def bgZVertex : bgZ _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star ZMul)

private theorem bgZ_isConnected : bgZ.IsConnected := by
  have hsub : Subsingleton (π₀ bgZ) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u, rfl⟩ := π₀.mk_surjective x
    obtain ⟨v, rfl⟩ := π₀.mk_surjective y
    have huv : u = v := by
      apply ComposableArrows.ext₀
      rfl
    rw [huv]
  exact (SSet.isConnected_iff_nonempty_unique bgZ).2
    ⟨⟨⟨π₀.mk bgZVertex⟩, fun _ ↦ hsub.elim _ _⟩⟩

private instance : Epi simplicialCircle_edge := by
  unfold simplicialCircle_edge
  exact epi_of_isColimit_cofork (colimit.isColimit _)

private def circleVertex : simplicialCircle _⦋0⦌ :=
  simplicialCircle_edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

private theorem circleVertex_eq_one :
    simplicialCircle_edge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = circleVertex :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (coequalizer.condition (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private theorem circle_vertex_eq (x : simplicialCircle _⦋0⦌) : x = circleVertex := by
  have hEpi0 : Epi (simplicialCircle_edge.app (op ⦋0⦌)) :=
    (NatTrans.epi_iff_epi_app simplicialCircle_edge).1 inferInstance (op ⦋0⦌)
  obtain ⟨v, rfl⟩ := (epi_iff_surjective _).1 hEpi0 x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · rfl
  · exact circleVertex_eq_one

private def circleLoopEdge : simplicialCircle.Edge circleVertex circleVertex :=
  SSet.Edge.mk (simplicialCircle_edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    (by
      have hnat := ConcreteCategory.congr_hom
        (simplicialCircle_edge.naturality (SimplexCategory.δ (n := 0) 1).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hsrc : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 0) 1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        apply stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
      exact hnat.symm.trans (congrArg (simplicialCircle_edge.app (op ⦋0⦌)) hsrc))
    (by
      have hnat := ConcreteCategory.congr_hom
        (simplicialCircle_edge.naturality (SimplexCategory.δ (n := 0) 0).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have htgt : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (n := 0) 0).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        apply stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
      exact hnat.symm.trans ((congrArg (simplicialCircle_edge.app (op ⦋0⦌)) htgt).trans
        circleVertex_eq_one))

private def bgZGen1 : (Δ[1] : SSet.{0}) ⟶ bgZ :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star ZMul) (X₁ := SingleObj.star ZMul)
      (show SingleObj.star ZMul ⟶ SingleObj.star ZMul from Multiplicative.ofAdd (1 : ℤ)))

private def circleToBGZ : simplicialCircle ⟶ bgZ :=
  coequalizer.desc bgZGen1 (by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl)

private theorem simplicialCircle_finite : simplicialCircle.Finite :=
  SSet.finite_of_epi simplicialCircle_edge

private theorem simplicialCircle_pathConnected : PathConnectedSpace (toTop.obj simplicialCircle) := by
  have hf : Epi (toTop.map simplicialCircle_edge) :=
    epi_of_isColimit_cofork
      (isColimitOfHasCoequalizerOfPreservesColimit toTop
        (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)))
  let : PathConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.pathConnectedSpace
  exact ((TopCat.epi_iff_surjective _).1 hf).pathConnectedSpace
    (toTop.map simplicialCircle_edge).hom.continuous

private theorem bgZToSingleObj_comp {x y z : bgZ _⦋0⦌}
    {e₁ : bgZ.Edge x y} {e₂ : bgZ.Edge y z} {e₃ : bgZ.Edge x z}
    (t : SSet.Edge.CompStruct e₁ e₂ e₃) :
    (e₁.edge : ComposableArrows (SingleObj ZMul) 1).hom ≫
      (e₂.edge : ComposableArrows (SingleObj ZMul) 1).hom =
      (e₃.edge : ComposableArrows (SingleObj ZMul) 1).hom := by
  let c : ComposableArrows (SingleObj ZMul) 2 := t.simplex
  have h0 : (e₂.edge : ComposableArrows (SingleObj ZMul) 1).hom = c.map' 1 2 := by
    rw [← t.d₀]; rfl
  have h2 : (e₁.edge : ComposableArrows (SingleObj ZMul) 1).hom = c.map' 0 1 := by
    rw [← t.d₂]; rfl
  have h1 : (e₃.edge : ComposableArrows (SingleObj ZMul) 1).hom = c.map' 0 2 := by
    rw [← t.d₁]; rfl
  rw [h2, h0, h1]
  exact (c.map'_comp 0 1 2).symm

private def bgZToSingleObj : bgZ.FundamentalGroupoid ⥤ SingleObj ZMul :=
  SSet.FundamentalGroupoid.desc
    (fun _ ↦ SingleObj.star ZMul)
    (fun e ↦ (e.edge : ComposableArrows (SingleObj ZMul) 1).hom)
    bgZToSingleObj_comp

private theorem bgZToSingleObj_map_homMk {x y : bgZ _⦋0⦌} (e : bgZ.Edge x y) :
    bgZToSingleObj.map (SSet.FundamentalGroupoid.homMk e) =
      (e.edge : ComposableArrows (SingleObj ZMul) 1).hom :=
  SSet.FundamentalGroupoid.desc_map_homMk _ _ bgZToSingleObj_comp e

private def singleObjToBGZEdge (g : ZMul) : bgZ.Edge bgZVertex bgZVertex :=
  SSet.Edge.mk
    (ComposableArrows.mk₁ (X₀ := SingleObj.star ZMul) (X₁ := SingleObj.star ZMul)
      (show SingleObj.star ZMul ⟶ SingleObj.star ZMul from g))
    (by apply ComposableArrows.ext₀; rfl)
    (by apply ComposableArrows.ext₀; rfl)

private lemma bgZ_edge_ext {a b : bgZ _⦋1⦌}
    (h : (a : ComposableArrows (SingleObj ZMul) 1).hom =
      (b : ComposableArrows (SingleObj ZMul) 1).hom) : a = b :=
  ComposableArrows.ext₁ rfl rfl (by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h)

private def singleObjToBGZ : SingleObj ZMul ⥤ bgZ.FundamentalGroupoid where
  obj _ := SSet.FundamentalGroupoid.mk bgZVertex
  map {_ _} g := SSet.FundamentalGroupoid.homMk (singleObjToBGZEdge g)
  map_id _ := by
    have hid : singleObjToBGZEdge (1 : ZMul) = SSet.Edge.id bgZVertex := by
      apply SSet.Edge.ext
      apply bgZ_edge_ext
      rfl
    change SSet.FundamentalGroupoid.homMk (singleObjToBGZEdge (1 : ZMul)) = _
    rw [hid, SSet.FundamentalGroupoid.homMk_id]
  map_comp {_ _ _} f g := by
    let c : ComposableArrows (SingleObj ZMul) 2 :=
      ComposableArrows.mk₂ (X₀ := SingleObj.star ZMul) (X₁ := SingleObj.star ZMul)
        (X₂ := SingleObj.star ZMul) f g
    have ht : SSet.Edge.CompStruct (singleObjToBGZEdge f) (singleObjToBGZEdge g)
        (singleObjToBGZEdge (f ≫ g)) := by
      refine SSet.Edge.CompStruct.mk c ?_ ?_ ?_
      · apply bgZ_edge_ext; rfl
      · apply bgZ_edge_ext; rfl
      · apply bgZ_edge_ext; rfl
    exact ht.homMk_comp.symm

private theorem bgZToSingleObj_isEquivalence : bgZToSingleObj.IsEquivalence := by
  have h1 : singleObjToBGZ ⋙ bgZToSingleObj = 𝟭 (SingleObj ZMul) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro _ _ g
    simp only [Functor.comp_map, Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    change bgZToSingleObj.map (SSet.FundamentalGroupoid.homMk (singleObjToBGZEdge g)) = g
    rw [bgZToSingleObj_map_homMk]
    rfl
  have h2 : bgZToSingleObj ⋙ singleObjToBGZ = 𝟭 bgZ.FundamentalGroupoid := by
    refine SSet.FundamentalGroupoid.functor_ext (fun x ↦ by
      change SSet.FundamentalGroupoid.mk bgZVertex = SSet.FundamentalGroupoid.mk x
      congr 1; apply ComposableArrows.ext₀; rfl) ?_
    intro x y e
    have hx : x = bgZVertex := by apply ComposableArrows.ext₀; rfl
    have hy : y = bgZVertex := by apply ComposableArrows.ext₀; rfl
    subst hx; subst hy
    simp only [Functor.comp_map, Functor.id_map]
    change singleObjToBGZ.map (bgZToSingleObj.map (SSet.FundamentalGroupoid.homMk e)) =
      eqToHom rfl ≫ SSet.FundamentalGroupoid.homMk e ≫ eqToHom rfl
    rw [eqToHom_refl, Category.id_comp, Category.comp_id, bgZToSingleObj_map_homMk]
    change SSet.FundamentalGroupoid.homMk (singleObjToBGZEdge _) = _
    congr 1
    apply SSet.Edge.ext
    apply bgZ_edge_ext
    rfl
  exact (CategoryTheory.Equivalence.mk bgZToSingleObj singleObjToBGZ
    (eqToIso h2.symm) (eqToIso h1)).isEquivalence_functor

private def toSingleObjZ : simplicialCircle.FundamentalGroupoid ⥤ SingleObj ZMul :=
  mapFundamentalGroupoid circleToBGZ ⋙ bgZToSingleObj

private def loopAut : Aut (SSet.FundamentalGroupoid.mk circleVertex) :=
  Aut.of ((Groupoid.isoEquivHom _ _).symm (SSet.FundamentalGroupoid.homMk circleLoopEdge))

private def fromSingleObjZ : SingleObj ZMul ⥤ simplicialCircle.FundamentalGroupoid where
  obj _ := SSet.FundamentalGroupoid.mk circleVertex
  map {_ _} g := (loopAut ^ (Multiplicative.toAdd (show ZMul from g))).asIso.hom
  map_id _ := by
    change (loopAut ^ (0 : ℤ)).asIso.hom = 𝟙 _
    simp
  map_comp {_ _ _} f g := by
    change (loopAut ^ (Multiplicative.toAdd ((show ZMul from g) * (show ZMul from f)))).asIso.hom =
      (loopAut ^ (Multiplicative.toAdd (show ZMul from f))).asIso.hom ≫
        (loopAut ^ (Multiplicative.toAdd (show ZMul from g))).asIso.hom
    rw [toAdd_mul, zpow_add]
    rfl

private theorem toSingleObjZ_loopEdge :
    toSingleObjZ.map (SSet.FundamentalGroupoid.homMk circleLoopEdge) =
      (show SingleObj.star ZMul ⟶ SingleObj.star ZMul from Multiplicative.ofAdd (1 : ℤ)) := by
  have hm : (mapFundamentalGroupoid circleToBGZ).map (SSet.FundamentalGroupoid.homMk circleLoopEdge) =
      SSet.FundamentalGroupoid.homMk (circleLoopEdge.map circleToBGZ) :=
    SSet.mapFundamentalGroupoid_map_homMk circleToBGZ circleLoopEdge
  change bgZToSingleObj.map ((mapFundamentalGroupoid circleToBGZ).map
    (SSet.FundamentalGroupoid.homMk circleLoopEdge)) = _
  rw [hm, bgZToSingleObj_map_homMk]
  have hedge : (circleLoopEdge.map circleToBGZ).edge =
      ComposableArrows.mk₁ (X₀ := SingleObj.star ZMul) (X₁ := SingleObj.star ZMul)
        (show SingleObj.star ZMul ⟶ SingleObj.star ZMul from Multiplicative.ofAdd (1 : ℤ)) := by
    change (simplicialCircle_edge ≫ circleToBGZ).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _
    have hfac : simplicialCircle_edge ≫ circleToBGZ = bgZGen1 := coequalizer.π_desc _ _
    rw [hfac]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 ⦋1⦌)
  rw [hedge]
  rfl

private theorem fromToSingleObjZ : fromSingleObjZ ⋙ toSingleObjZ = 𝟭 (SingleObj ZMul) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro _ _ g
  simp only [Functor.comp_map, Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  let φ : Aut (SSet.FundamentalGroupoid.mk circleVertex) →* ZMul :=
    { toFun := fun u ↦ toSingleObjZ.map u.asIso.hom
      map_one' := toSingleObjZ.map_id _
      map_mul' := fun u v ↦ by
        change toSingleObjZ.map (v.asIso.hom ≫ u.asIso.hom) =
          (show ZMul from toSingleObjZ.map u.asIso.hom) *
            (show ZMul from toSingleObjZ.map v.asIso.hom)
        exact toSingleObjZ.map_comp v.asIso.hom u.asIso.hom }
  change φ (loopAut ^ (Multiplicative.toAdd (show ZMul from g))) = show ZMul from g
  rw [map_zpow]
  have hgen : φ loopAut = Multiplicative.ofAdd (1 : ℤ) := toSingleObjZ_loopEdge
  rw [hgen, ← ofAdd_zsmul]
  simp [ofAdd_toAdd]

private theorem toFromSingleObjZ :
    toSingleObjZ ⋙ fromSingleObjZ = 𝟭 simplicialCircle.FundamentalGroupoid := by
  refine SSet.FundamentalGroupoid.functor_ext (fun x ↦ congrArg SSet.FundamentalGroupoid.mk
    (circle_vertex_eq x).symm) ?_
  intro x y e
  have hx := circle_vertex_eq x
  have hy := circle_vertex_eq y
  subst hx; subst hy
  simp only [Functor.comp_map, Functor.id_map]
  change fromSingleObjZ.map (toSingleObjZ.map (SSet.FundamentalGroupoid.homMk e)) =
    eqToHom rfl ≫ SSet.FundamentalGroupoid.homMk e ≫ eqToHom rfl
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hEpi1 : Epi (simplicialCircle_edge.app (op ⦋1⦌)) :=
    (NatTrans.epi_iff_epi_app simplicialCircle_edge).1 inferInstance (op ⦋1⦌)
  obtain ⟨s, hs⟩ := (epi_iff_surjective _).1 hEpi1 e.edge
  let f : Fin 2 →o Fin 2 := stdSimplex.asOrderHom s
  have hcases : (f 0 = 0 ∧ f 1 = 0) ∨ (f 0 = 1 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 1) := by
    have hle : f 0 ≤ f 1 := f.monotone (Fin.zero_le 1)
    rcases Fin.eq_zero_or_eq_succ (f 0) with h0 | ⟨i0, h0⟩
    · rcases Fin.eq_zero_or_eq_succ (f 1) with h1 | ⟨i1, h1⟩
      · left; exact ⟨h0, h1⟩
      · right; right; exact ⟨h0, h1.trans (congrArg Fin.succ (Subsingleton.elim i1 0))⟩
    · have h0' : f 0 = 1 := h0.trans (congrArg Fin.succ (Subsingleton.elim i0 0))
      rw [h0'] at hle
      right; left; exact ⟨h0', le_antisymm (Fin.le_last _) hle⟩
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hs_eq : s = (Δ[1] : SSet.{0}).σ 0 (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have he_eq : e = SSet.Edge.id circleVertex := by
      apply SSet.Edge.ext
      rw [← hs, hs_eq]
      exact ConcreteCategory.congr_hom
        (simplicialCircle_edge.naturality (SimplexCategory.σ (n := 0) 0).op) _
    rw [he_eq, SSet.FundamentalGroupoid.homMk_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  · have hs_eq : s = (Δ[1] : SSet.{0}).σ 0 (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have he_eq : e = SSet.Edge.id circleVertex := by
      apply SSet.Edge.ext
      rw [← hs, hs_eq]
      have hnat := ConcreteCategory.congr_hom
        (simplicialCircle_edge.naturality (SimplexCategory.σ (n := 0) 0).op)
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
      exact hnat.trans (congrArg (simplicialCircle.σ 0) circleVertex_eq_one)
    rw [he_eq, SSet.FundamentalGroupoid.homMk_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  · have hs_eq : s = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    have he_eq : e = circleLoopEdge := by
      apply SSet.Edge.ext
      rw [← hs, hs_eq]
      rfl
    rw [he_eq, toSingleObjZ_loopEdge]
    change (loopAut ^ (1 : ℤ)).asIso.hom = SSet.FundamentalGroupoid.homMk circleLoopEdge
    simp [loopAut]

private theorem bijective_mapFundamentalGroupoid_circleToBGZ :
    Function.Bijective ((mapFundamentalGroupoid circleToBGZ).map
      (X := SSet.FundamentalGroupoid.mk circleVertex)
      (Y := SSet.FundamentalGroupoid.mk circleVertex)) := by
  let eCat : simplicialCircle.FundamentalGroupoid ≌ SingleObj ZMul :=
    CategoryTheory.Equivalence.mk toSingleObjZ fromSingleObjZ
      (eqToIso toFromSingleObjZ.symm) (eqToIso fromToSingleObjZ)
  have hTo : Function.Bijective (toSingleObjZ.map
      (X := SSet.FundamentalGroupoid.mk circleVertex)
      (Y := SSet.FundamentalGroupoid.mk circleVertex)) :=
    eCat.fullyFaithfulFunctor.map_bijective _ _
  let : bgZToSingleObj.IsEquivalence := bgZToSingleObj_isEquivalence
  have hBG : Function.Bijective (bgZToSingleObj.map
      (X := (mapFundamentalGroupoid circleToBGZ).obj (SSet.FundamentalGroupoid.mk circleVertex))
      (Y := (mapFundamentalGroupoid circleToBGZ).obj (SSet.FundamentalGroupoid.mk circleVertex))) :=
    (Functor.FullyFaithful.ofFullyFaithful bgZToSingleObj).map_bijective _ _
  exact (Function.Bijective.of_comp_iff' hBG _).1 hTo

private theorem idBGZ_bijective_based_end :
    Function.Bijective ((mapHomotopyCategory (𝟙 bgZ)).map
      (X := HomotopyCategory.mk bgZVertex) (Y := HomotopyCategory.mk bgZVertex)) := by
  have hId : mapHomotopyCategory (𝟙 bgZ) = 𝟭 bgZ.HomotopyCategory :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id bgZ)
  rw [hId]
  exact Function.bijective_id

/-- Concrete initial stage for the nontrivial fundamental group `G = Multiplicative ℤ`. -/
def circleInitialStage : ConnectedWallStage (𝟙 bgZ) 1 :=
  letI : bgZ.IsConnected := bgZ_isConnected
  letI : simplicialCircle.Finite := simplicialCircle_finite
  letI : PathConnectedSpace (toTop.obj simplicialCircle) := simplicialCircle_pathConnected
  initialConnectedWallStage_of_piOneSource (𝟙 bgZ) bgZVertex idBGZ_bijective_based_end
    circleToBGZ circleVertex bijective_mapFundamentalGroupoid_circleToBGZ

/-- **Nontrivial `π₁ = ℤ` concrete initial stage witness**: `simplicialCircle ⟶ BG (Multiplicative ℤ)`
instantiates `ConnectedWallStage (𝟙 (BG (Multiplicative ℤ))) 1`, with nontrivial group
`Multiplicative ℤ`, simply connected universal cover, vanishing relative cover homology
through degree `1`, and surjective degree-`2` disk classes in the universal cover. -/
theorem circleBGZ_initialStage_witness :
    Nontrivial ZMul ∧
      circleInitialStage.source = simplicialCircle ∧
      WallDiskClassesSurjective (simplicialCover.map circleInitialStage.map (𝟙 bgZ)) 2 ∧
      (∀ k ≤ 1, IsZero ((simplicialCover.liftedMappingCylinderPair circleInitialStage.map (𝟙 bgZ)).homology
        (C := AddCommGrpCat.{0}) (AddCommGrpCat.of (ULift.{0} ℤ)) k)) ∧
      (∃ N : ℕ, (simplicialCover (circleInitialStage.map ≫ 𝟙 bgZ)).HasDimensionLT N) := by
  let : bgZ.IsConnected := bgZ_isConnected
  have hCoverBG : SimplyConnectedSpace (toTop.obj (simplicialCover (𝟙 bgZ))) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end (𝟙 bgZ) bgZVertex
      idBGZ_bijective_based_end
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    rfl,
    circleInitialStage.wallDiskClassesSurjective_cover hCoverBG Nat.zero_lt_one,
    fun k hk ↦ circleInitialStage.liftedMappingCylinderPair_homology_isZero k hk,
    circleInitialStage.cover_hasDimensionLT⟩

/-- The `WallCoverAttachmentComparison` bridge produces an actual `ℤ[ℤ]`-module basis for
any disk family attached to the `simplicialCircle ⟶ BG (Multiplicative ℤ)` stage. -/
theorem circleBGZ_attachmentBasis_witness {J : Type 0} {n : ℕ}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair circleToBGZ)) n)
    (β : TopCat.toSSet.obj (toTop.obj (mappingCylinder circleToBGZ)) ⟶ bgZ) :
    (∃ basis : Module.Basis J (MonoidAlgebra ℤ ZMul) ((realizedCoverRelative disks β).homology n),
      ∀ j, basis j = (realizedCoverRelative disks β).homologyπ n (realizedCoverCellCycle disks β j)) ∧
    ∀ k, k ≠ n → IsZero ((realizedCoverRelative disks β).homology k) :=
  ⟨circleInitialStage.relativeCoverAttachmentBasis disks β,
    fun k hk ↦ circleInitialStage.relativeCoverAttachmentHomology_isZero_of_ne disks β k hk⟩

/-! ### Example 2: Nonconstant Kan-interval end-to-end induction & closure witness (`G = PUnit`) -/

private abbrev kanInterval : KanCat.{0} :=
  ⟨kanReplacement.obj (Δ[1] : SSet.{0}), kanComplex_kanReplacement _⟩

private abbrev intervalUnit : (Δ[1] : SSet.{0}) ⟶ kanInterval.obj :=
  kanReplacementUnit.app (Δ[1] : SSet.{0})

private def toBGPUnit (S : SSet.{0}) : S ⟶ BG PUnit.{1} where
  app _ := TypeCat.ofHom fun _ ↦ ComposableArrows.mkOfObjOfMapSucc
    (fun _ ↦ SingleObj.star PUnit.{1}) (fun _ ↦ PUnit.unit)
  naturality _ _ _ := by
    ext _
    apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim (α := PUnit.{1}) _ _)

private theorem bgPUnit_homotopyCategory_subsingleton :
    ∀ x y : (BG PUnit.{1}).HomotopyCategory, Subsingleton (x ⟶ y) := by
  intro x y
  let e : (BG PUnit.{1}).HomotopyCategory ≌ SingleObj PUnit.{1} :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of.{0, 0} (SingleObj PUnit.{1})))
  have hSub : Subsingleton (e.functor.obj x ⟶ e.functor.obj y) := inferInstanceAs (Subsingleton PUnit.{1})
  exact ⟨fun a b ↦ e.fullyFaithfulFunctor.map_injective (hSub.elim _ _)⟩

private theorem kanInterval_isConnected : kanInterval.obj.IsConnected := by
  have hη : simplicialGeometricWeakEquivalences intervalUnit :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit _)
  have hPath : PathConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.pathConnectedSpace
  have hΔ : (Δ[1] : SSet.{0}).IsConnected := by
    let e := realizationComponentEquiv (Δ[1] : SSet.{0})
    exact (SSet.isConnected_iff_nonempty_unique _).2
      ⟨⟨⟨e.symm (ZerothHomotopy.mk (Classical.arbitrary _))⟩,
        fun _ ↦ e.injective.subsingleton.elim _ _⟩⟩
  have hIso : IsIso (π₀Functor.map intervalUnit) :=
    simplicialGeometricWeakEquivalences_invertedBy_components intervalUnit hη
  let e : π₀ (Δ[1] : SSet.{0}) ≃ π₀ kanInterval.obj := (asIso (π₀Functor.map intervalUnit)).toEquiv
  exact (SSet.isConnected_iff_nonempty_unique kanInterval.obj).2
    ⟨⟨⟨e (Classical.arbitrary _)⟩, fun _ ↦ e.symm.injective.subsingleton.elim _ _⟩⟩

/-- **Nonconstant Kan-interval end-to-end witness**: the nonconstant anodyne inclusion
`Δ[1] ⟶ kanReplacement.obj Δ[1]` (sending `0 ≠ 1` to distinct vertices) drives the full
connected Wall induction pipeline (`initialConnectedWallStage_of_piOneSource`,
`ConnectedWallStage.weaken`, `ConnectedWallStage.ofHomotopy`,
`connectedWallStage_induction_of_diskSurjective`, and
`finiteOriginalKanModel_of_acyclicTrivialCoverStage`). -/
theorem kanInterval_endToEnd_witness :
    intervalUnit.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≠
      intervalUnit.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
    ∃ K : SSet.{0}, K.Finite ∧
      ∃ g : K ⟶ kanInterval.obj, simplicialGeometricWeakEquivalences g := by
  let : kanInterval.obj.KanComplex := kanInterval.property
  let : kanInterval.obj.IsConnected := kanInterval_isConnected
  have hηAno : SSet.anodyneExtensions intervalUnit := anodyneExtensions_kanReplacementUnit _
  have hηGeo : simplicialGeometricWeakEquivalences intervalUnit :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions hηAno
  have hMono : Mono intervalUnit :=
    anodyneExtensions_le_monomorphisms _ hηAno
  have hNe : intervalUnit.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≠
      intervalUnit.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    intro heq
    have hm := (NatTrans.mono_iff_mono_app intervalUnit).1 hMono (op ⦋0⦌)
    have h01 := (mono_iff_injective _).1 hm heq
    have hfin : (0 : Fin 2) = 1 := stdSimplex.obj₀Equiv.symm.injective h01
    exact absurd hfin (by decide)
  let α : kanInterval.obj ⟶ BG PUnit.{1} := toBGPUnit kanInterval.obj
  let v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let x₀ : kanInterval.obj _⦋0⦌ := intervalUnit.app (op ⦋0⦌) v₀
  have hEndSub : Subsingleton (HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₀) := by
    let : (mapFundamentalGroupoid intervalUnit).IsEquivalence :=
      isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences hηGeo
    have hΔSub : Subsingleton (SSet.FundamentalGroupoid.mk v₀ ⟶ SSet.FundamentalGroupoid.mk v₀) := by
      let := standardSimplex_simplyConnected 1
      have hΔSC : SimplyConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
        (SimplexCategory.toTopHomeo.{0} ⦋1⦌).toHomotopyEquiv.simplyConnectedSpace
      let : (mapFundamentalGroupoid (sSetTopAdj.unit.app (Δ[1] : SSet.{0}))).IsEquivalence :=
        isEquivalence_mapFundamentalGroupoid_singularRealizationUnit _
      let : ((toTop ⋙ TopCat.toSSet).obj (Δ[1] : SSet.{0})).KanComplex :=
        FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex _
      let e := (mapFundamentalGroupoid (sSetTopAdj.unit.app (Δ[1] : SSet.{0}))).asEquivalence.trans
        ((Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid _)).symm.trans
          (Cat.equivOfIso (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid _)))
      have hTopSub : Subsingleton (e.functor.obj (SSet.FundamentalGroupoid.mk v₀) ⟶
          e.functor.obj (SSet.FundamentalGroupoid.mk v₀)) :=
        ⟨fun a b ↦ (((simply_connected_iff_unique_homotopic _).1 hΔSC).2 _ _).some.uniq _ |>.trans
          ((((simply_connected_iff_unique_homotopic _).1 hΔSC).2 _ _).some.uniq _).symm⟩
      exact ⟨fun a b ↦ e.fullyFaithfulFunctor.map_injective (hTopSub.elim _ _)⟩
    have hKanSub : Subsingleton (SSet.FundamentalGroupoid.mk x₀ ⟶ SSet.FundamentalGroupoid.mk x₀) := by
      refine ⟨fun a b ↦ ?_⟩
      have hsurj := (Functor.FullyFaithful.ofFullyFaithful (mapFundamentalGroupoid intervalUnit)).map_surjective
        (X := SSet.FundamentalGroupoid.mk v₀) (Y := SSet.FundamentalGroupoid.mk v₀)
      obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      exact congrArg _ (hΔSub.elim a' b')
    exact ⟨fun a b ↦
      (Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid kanInterval.obj)).fullyFaithfulFunctor.map_injective
        (hKanSub.elim _ _)⟩
  have hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)) := by
    have hTgt : Subsingleton ((mapHomotopyCategory α).obj (HomotopyCategory.mk x₀) ⟶
        (mapHomotopyCategory α).obj (HomotopyCategory.mk x₀)) :=
      bgPUnit_homotopyCategory_subsingleton _ _
    exact ⟨fun _ _ _ ↦ hEndSub.elim _ _, fun b ↦ ⟨𝟙 _, hTgt.elim _ _⟩⟩
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x₀ hα
  let : PathConnectedSpace (toTop.obj (Δ[1] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm.pathConnectedSpace
  have hηFG : Function.Bijective ((mapFundamentalGroupoid intervalUnit).map
      (X := SSet.FundamentalGroupoid.mk v₀) (Y := SSet.FundamentalGroupoid.mk v₀)) := by
    let : (mapFundamentalGroupoid intervalUnit).IsEquivalence :=
      isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences hηGeo
    exact (Functor.FullyFaithful.ofFullyFaithful (mapFundamentalGroupoid intervalUnit)).map_bijective _ _
  let s1 : ConnectedWallStage α 1 :=
    initialConnectedWallStage_of_piOneSource α x₀ hα intervalUnit v₀ hηFG
  let s1' : ConnectedWallStage α 1 :=
    s1.ofHomotopy (SSet.RelativeMorphism.Homotopy.refl (SSet.RelativeMorphism.botEquiv.symm intervalUnit))
  let _s0 : ConnectedWallStage α 0 := s1'.weaken (Nat.zero_le 1)
  have hInd : HasConnectedWallStage α 1 :=
    connectedWallStage_induction_of_diskSurjective α hCoverX Nat.zero_lt_one ⟨s1'⟩ le_rfl
      (fun _ hm hlt ↦ (Nat.not_lt_of_ge hm hlt).elim)
  obtain ⟨s⟩ := hInd
  have hCovAno : SSet.anodyneExtensions (simplicialCover.map intervalUnit α) :=
    simplicialCover.anodyneExtensions_map hηAno α
  have hZeroAll : ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map intervalUnit α)).homology
      (C := AddCommGrpCat.{0}) (AddCommGrpCat.of (ULift.{0} ℤ)) k) := by
    let R := AddCommGrpCat.of (ULift.{0} ℤ)
    have : QuasiIso (SSet.chainComplexMap (simplicialCover.map intervalUnit α) R) :=
      quasiIso_chainComplexMap_of_anodyneExtensions R hCovAno
    exact (isZero_mappingCylinderPair_homology_iff _ R).2 fun k ↦
      (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  exact ⟨hNe, finiteOriginalKanModel_of_acyclicTrivialCoverStage α hCoverX
    s1.finite intervalUnit s1.simplyConnectedCover hZeroAll⟩

end

end HigherToposTheory.Examples.ConnectedWallFiniteStageInduction
