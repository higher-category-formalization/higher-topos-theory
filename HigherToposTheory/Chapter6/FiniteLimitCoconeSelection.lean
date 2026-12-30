module

public import HigherToposTheory.Chapter6.FiniteLimitCoconeFibers
import all HigherToposTheory.Chapter6.CatInfinityLexCocone
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Exact legs in strict fibers of an ambient cocone

The extension of each original leg and the apex edge are two faces of
an actual Cat∞ triangle. Its third face detects the left exactness of the
resulting leg on the original diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (prefixPointJoinStdIso prefixPointJoinStdIso_base)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private abbrev joinMap := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}

private theorem prefixPointJoinStdIso_zero :
    prefixPointJoinStdIso.{u} 0 = LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0 := by
  apply Iso.ext
  have h : (LeanFormalizations.Quasicategories.prefixPointOrdinalIso 0).hom = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    exact LeanFormalizations.Quasicategories.prefixPointOrdinalIso_value 0 i
  change _ ≫ stdSimplex.map (LeanFormalizations.Quasicategories.prefixPointOrdinalIso 0).hom = _
  rw [h, show SSet.stdSimplex.{u}.map (𝟙 ⦋1⦌) = 𝟙 (Δ[1] : SSet.{u}) from
    CategoryTheory.Functor.map_id SSet.stdSimplex.{u} _]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- A cocone over an edge and its two endpoint legs form a triangle on the
original supplied maps, with the edge on the face opposite its apex. -/
theorem exists_rightConeEdgeTriangle {K X : SSet.{u}}
    (q : simplicialRightCone K ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ σ = e ≫ simplicialRightConeDiagram.app K ≫ q ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = coconeLeg q (stdSimplex.δ (0 : Fin 2) ≫ e) ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = coconeLeg q (stdSimplex.δ (1 : Fin 2) ≫ e) := by
  let A := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0
  let B := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let σ := A.inv ≫ joinMap.map (e ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q
  have hBase : stdSimplex.δ (2 : Fin 3) ≫ A.inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
    apply (cancel_mono A.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 1 0).trans ?_).symm
    exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ 2)
  have hSide (i : Fin 2) : stdSimplex.δ i.castSucc ≫ σ = coconeLeg q (stdSimplex.δ i ≫ e) := by
    have hn : B.inv ≫ joinMap.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ A.hom =
        stdSimplex.δ i.castSucc := by
      have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hn
      have hh : B.inv ≫ B.hom ≫ stdSimplex.map
          (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌)) = stdSimplex.δ i.castSucc := by
        rw [Iso.inv_hom_id_assoc]
        have hOrd : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
            SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
        exact congrArg SSet.stdSimplex.map hOrd
      exact (congrArg (B.inv ≫ ·) hn).trans hh
    have hh : joinMap.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        B.hom ≫ stdSimplex.δ i.castSucc ≫ A.inv := by
      apply (cancel_epi B.inv).1
      apply (cancel_mono A.hom).1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hn
    have hδ : stdSimplex.δ i.castSucc ≫ A.inv =
        B.inv ≫ joinMap.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [hh, Iso.inv_hom_id_assoc]
    dsimp only [σ]
    rw [← Category.assoc, hδ, coconeLeg, prefixPointJoinStdIso_zero]
    simp only [Category.assoc]
    apply congrArg (B.inv ≫ ·)
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  refine ⟨σ, ?_, hSide 0, hSide 1⟩
  dsimp only [σ]
  rw [← Category.assoc, hBase, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  rfl

/-- The long leg of a Cat∞ triangle is left exact exactly when its
composite of the first two original functors is left exact. -/
theorem triangleLong_exact_iff (σ : (Δ[2] : SSet.{u+1}) ⟶ catInfinity.{u})
    {A B E : SmallQuasicategory.{u}} (f : A.val ⟶ B.val) (g : B.val ⟶ E.val)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A B).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv B E).symm g).val) :
    PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (stdSimplex.δ (1 : Fin 3) ≫ σ)) ↔
      PreservesFiniteLimitDiagrams (f ≫ g) := by
  obtain ⟨h, he, hNat⟩ := CatEdge.exists_triangleLongFunctor σ f g hf hg
  rw [he, CatEdge.edgeFunctor_edgeEquiv_iff (fun f ↦ PreservesFiniteLimitDiagrams f)]
  let : E.val.Quasicategory := E.property
  exact ⟨fun hf ↦ hf.of_areHomotopic hNat, fun hg ↦ hg.of_areHomotopic hNat.symm⟩


set_option backward.isDefEq.respectTransparency false in
private theorem coconeLeg_restrictBase {J X : SSet.{u}} (b : simplicialRightCone (simplicialRightCone J) ⟶ X)
    (j : (Δ[0] : SSet.{u}) ⟶ J) :
    coconeLeg b (j ≫ simplicialRightConeDiagram.app J) =
      coconeLeg (simplicialRightConeFunctor.map (simplicialRightConeDiagram.app J) ≫ b) j := by
  unfold coconeLeg
  have hf : simplicialRightConeFunctor.map (simplicialRightConeDiagram.app J) =
      joinMap.map ((simplicialRightConeDiagram.app J) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by rfl
  rw [hf, ← Category.assoc (joinMap.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))),
    ← Functor.map_comp, prod_comp, Category.id_comp]

/-- Over a fixed ambient cone, each leg of the extension of the original
diagram is exact exactly when that leg's composite with the actual map of
apices is exact. This uses the original triangle on the stage, the ambient
cone apex, and the fixed target. -/
theorem exactExtendedLeg_iff {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    (b : simplicialRightCone (simplicialRightCone J) ⟶ catInfinity.{u})
    (hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c)
    {E : SmallQuasicategory.{u}} (g : (coconeApex c).val ⟶ E.val)
    (hg : coconeLeg b (simplicialRightConePoint.app J) = ((catInfinity.edgeEquiv (coconeApex c) E).symm g).val)
    (j : J _⦋0⦌) :
    PreservesFiniteLimitDiagrams
        (CatEdge.edgeFunctor
          (coconeLeg (simplicialRightConeFunctor.map (simplicialRightConeDiagram.app J) ≫ b)
            (SSet.yonedaEquiv.symm j))) ↔
      PreservesFiniteLimitDiagrams (coconeLegFunctor c j ≫ g) := by
  let v := SSet.yonedaEquiv.symm j
  let e := coconeLeg (𝟙 (simplicialRightCone J)) v
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ e = v ≫ simplicialRightConeDiagram.app J := by
    simp only [e, coconeLeg_source, Category.comp_id]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialRightConePoint.app J := by
    simp only [e, coconeLeg_target, Category.comp_id]
  have hLeg : e ≫ c = coconeLeg c v := by
    simp only [e, coconeLeg, Category.assoc]
    exact congrArg ((prefixPointJoinStdIso 0).inv ≫ joinMap.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫ ·)
      (Category.id_comp c)
  obtain ⟨σ, h₀, h₁, h₂⟩ := exists_rightConeEdgeTriangle b e
  rw [hb, hLeg, coconeLeg_eq_edgeEquiv] at h₀
  rw [hTarget, hg] at h₁
  rw [hSource, coconeLeg_restrictBase] at h₂
  change PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (coconeLeg
    (simplicialRightConeFunctor.map (simplicialRightConeDiagram.app J) ≫ b) v)) ↔
    PreservesFiniteLimitDiagrams (coconeLegFunctor c j ≫ g)
  exact (congrArg (fun edge ↦ PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor edge)) h₂).symm ▸
    (triangleLong_exact_iff σ _ _ h₀ h₁)

/-- The map of apices in an original joined extension, read with the
specified source and target vertices. -/
def extendedApexFunctor {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    (b : simplicialRightCone (simplicialRightCone J) ⟶ catInfinity.{u})
    (hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c) :
    (coconeApex c).val ⟶ (coconeApex b).val :=
  catInfinity.edgeEquiv _ _ ⟨coconeLeg b (simplicialRightConePoint.app J), by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (1 : Fin 2) ≫ coconeLeg b (simplicialRightConePoint.app J))) = _
    rw [coconeLeg_source, hb], by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) ≫ coconeLeg b (simplicialRightConePoint.app J))) = _
    rw [coconeLeg_target]⟩

theorem coconeLeg_apex_eq_edgeEquiv {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    (b : simplicialRightCone (simplicialRightCone J) ⟶ catInfinity.{u})
    (hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c) :
    coconeLeg b (simplicialRightConePoint.app J) =
      ((catInfinity.edgeEquiv (coconeApex c) (coconeApex b)).symm (extendedApexFunctor c b hb)).val := by
  unfold extendedApexFunctor
  rw [Equiv.symm_apply_apply]

/-- The vertex selection on the original cone fiber is exactly the
stagewise left-exact predicate evaluated on the given map of apices. -/
theorem exactExtension_iff_stagewise {J : SSet.{u+1}}
    (c : simplicialRightCone J ⟶ catInfinity.{u})
    (b : simplicialRightCone (simplicialRightCone J) ⟶ catInfinity.{u})
    (hb : simplicialRightConeDiagram.app (simplicialRightCone J) ≫ b = c) :
    (∀ j : (Δ[0] : SSet.{u+1}) ⟶ J,
      PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor
        (coconeLeg (simplicialRightConeFunctor.map (simplicialRightConeDiagram.app J) ≫ b) j))) ↔
      ∀ j : J _⦋0⦌, PreservesFiniteLimitDiagrams
        (coconeLegFunctor c j ≫ extendedApexFunctor c b hb) := by
  have h (j : J _⦋0⦌) := exactExtendedLeg_iff c b hb _ (coconeLeg_apex_eq_edgeEquiv c b hb) j
  constructor
  · intro H j
    exact (h j).1 (H (SSet.yonedaEquiv.symm j))
  · intro H j
    have hj := (h (SSet.yonedaEquiv j)).2 (H (SSet.yonedaEquiv j))
    have he : SSet.yonedaEquiv.symm (SSet.yonedaEquiv j) = j := Equiv.symm_apply_apply _ _
    exact he ▸ hj

end
end HigherToposTheory.FiniteLimitColimit
