module

import all HigherToposTheory.Chapter5.PresentableCorepresentability.ConeIdempotent
import all HigherToposTheory.Chapter5.PresentableCorepresentability.PointLocalization
import HigherToposTheory.Chapter2.NerveSimplices
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier

/-!
# Corepresenting point of the split identity cone
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

open WalkingRetract (X Y i r)

private theorem idemSimplexZero :
    SSet.yonedaEquiv.symm (idemChainE 0 : (Idem : SSet.{u}) _⦋0⦌) =
      NerveSimplices.point (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) := by
  change SSet.yonedaEquiv.symm (idemChainE 0 : (Idem : SSet.{u}) _⦋0⦌) =
    (SSet.yonedaEquiv (X := (Idem : SSet.{u})) (n := ⦋0⦌)).symm
      (ComposableArrows.mk₀ (SingleObj.star (ULift.{u} WalkingIdempotentEnd)))
  exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)

private theorem idemSimplexOne :
    SSet.yonedaEquiv.symm (idemChainE 1 : (Idem : SSet.{u}) _⦋1⦌) ≫ idemToIdemPlus.{u} =
      NerveSimplices.edge (r ≫ i) := by
  let e : (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) ⟶
      (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) := ULift.up .idempotent
  have he : SSet.yonedaEquiv.symm (idemChainE 1 : (Idem : SSet.{u}) _⦋1⦌) =
      NerveSimplices.edge e := by
    change SSet.yonedaEquiv.symm (idemChainE 1 : (Idem : SSet.{u}) _⦋1⦌) =
      (SSet.yonedaEquiv (X := (Idem : SSet.{u})) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ e)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl rfl)
  rw [he]
  let j := WalkingRetract.idemInclusion.{u}
  exact (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ e) (nerveMap j)).trans
    (congrArg (SSet.yonedaEquiv (X := IdemPlus.{u}) (n := ⦋1⦌)).symm
      (nerveMap_app_mk₁ j e))

private def coneSelfEdge {T : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ T) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) T :=
  (prefixSimplexIso 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ a)

private theorem coneSelfEdge_start {T : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ T) :
    edgeStart ≫ coneSelfEdge a = simplicialJoinInl (Δ[0] : SSet.{u}) T := by
  have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (prefixSimplexIso 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    simp [prefixSimplexIso, prefixOrdinalIso, simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
      SimplexCategory.δ (1 : Fin 2))
  change stdSimplex.δ (1 : Fin 2) ≫ (prefixSimplexIso 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ a) = _
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInl_naturality, Category.id_comp]

private theorem coneSelfEdge_end {T : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ T) :
    edgeEnd ≫ coneSelfEdge a = a ≫ simplicialJoinInr (Δ[0] : SSet.{u}) T := by
  change stdSimplex.δ (0 : Fin 2) ≫ (prefixSimplexIso 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ a) = _
  rw [← prefixSimplexIso_inr, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInr_naturality]

private theorem pointIso_of_split_identityCone {T A : SSet.{u}} (σ : T ⟶ A)
    (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T)
    (ψ : IdemPlus.{u} ⟶ T) (hψ : idemToIdemPlus ≫ ψ = coherentIdempotentOfIdentityCone q hq) :
    W A (overCompose (nervePointOver ψ Y) σ) := by
  let L := LC A
  let a := simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ q
  let x := nervePointOver ψ X
  let y := nervePointOver ψ Y
  let qσ := q ≫ σ
  let I := simplicialJoinInl (Δ[0] : SSet.{u}) T
  let J := simplicialJoinInr (Δ[0] : SSet.{u}) T
  have hx : x = a := by
    change NerveSimplices.point X ≫ ψ = a
    let j := WalkingRetract.idemInclusion.{u}
    let z : WalkingIdempotent.{u} := SingleObj.star _
    have he : NerveSimplices.point z ≫ idemToIdemPlus.{u} =
        NerveSimplices.point X :=
      (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₀ z) (nerveMap j)).trans
        (congrArg (SSet.yonedaEquiv (X := IdemPlus.{u}) (n := ⦋0⦌)).symm (nerveMap_app_mk₀ j z))
    rw [← he, idemSimplexZero.symm, Category.assoc, hψ,
      coherentIdempotentOfIdentityCone_simplex q hq 0]
    rfl
  let m : Over.mk (x ≫ σ) ⟶ Over.mk σ := overCompose x σ
  let n : Over.mk (y ≫ σ) ⟶ Over.mk σ := overCompose y σ
  let i₀ : Over.mk (x ≫ σ) ⟶ Over.mk qσ :=
    Over.homMk I ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) hx.symm))
  let j₀ : Over.mk σ ⟶ Over.mk qσ :=
    Over.homMk J ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ) hq).trans (Category.id_comp σ)))
  let b : Over.mk qσ ⟶ Over.mk σ := overCompose q σ
  let : IsIso (L.map i₀) := Localization.inverts L _ _
    (covariantHEquivalences_of_isLeftAnodyne i₀ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
      (leftAnodyneExtensions_simplicialJoinInl_point T)))
  let s := L.map j₀ ≫ inv (L.map i₀)
  have hi : i₀ ≫ b = m := Over.OverMorphism.ext hx.symm
  have hj : j₀ ≫ b = 𝟙 (Over.mk σ) := Over.OverMorphism.ext hq
  have hs : s ≫ L.map m = 𝟙 _ := by
    dsimp only [s]
    rw [Category.assoc, ← hi, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp, hj]
    exact L.map_id _
  let α : L.obj (Over.mk (y ≫ σ)) ⟶ L.obj (Over.mk (x ≫ σ)) :=
    nervePointAction (ψ ≫ σ) r
  let β : L.obj (Over.mk (x ≫ σ)) ⟶ L.obj (Over.mk (y ≫ σ)) :=
    nervePointAction (ψ ≫ σ) i
  have hα : α ≫ L.map m = L.map n := by
    let e := NerveSimplices.edge r ≫ ψ
    have hra : edgeStart ≫ e = x := by dsimp only [e, x, nervePointOver]; rw [← Category.assoc, NerveSimplices.edge_source]
    have hrb : edgeEnd ≫ e = y := by dsimp only [e, y, nervePointOver]; rw [← Category.assoc, NerveSimplices.edge_target]
    exact pointAction_into σ e hra hrb rfl rfl (Category.assoc _ _ _) _ _
  have hαβ : α ≫ β = 𝟙 _ := by
    rw [nervePointAction_comp (ψ ≫ σ) i r, show i ≫ r = 𝟙 Y from rfl, nervePointAction_id]
    rfl
  have hSelf : NerveSimplices.edge (r ≫ i) ≫ ψ = coneSelfEdge a ≫ q := by
    rw [← idemSimplexOne, Category.assoc, hψ, coherentIdempotentOfIdentityCone_simplex q hq 1]
    rfl
  have hEnd : β ≫ α ≫ L.map i₀ = L.map m ≫ L.map j₀ := by
    rw [← Category.assoc, nervePointAction_comp (ψ ≫ σ) r i, ← Functor.map_comp]
    have h0 : edgeStart ≫ coneSelfEdge a = I := coneSelfEdge_start a
    have h1 : edgeEnd ≫ coneSelfEdge a = x ≫ J := (coneSelfEdge_end a).trans
      (congrArg (· ≫ J) hx.symm)
    have he : coneSelfEdge a ≫ qσ = NerveSimplices.edge (r ≫ i) ≫ ψ ≫ σ := by
      rw [← Category.assoc, ← hSelf, Category.assoc]
    have hend := pointAction_into qσ (coneSelfEdge a) h0 h1 i₀.w (by
      rw [Category.assoc, ← Category.assoc J q σ, hq, Category.id_comp])
      he (by rw [← Category.assoc, NerveSimplices.edge_source]; rfl)
      (by rw [← Category.assoc, NerveSimplices.edge_target]; rfl)
    exact hend
  have hβα : β ≫ α = L.map m ≫ s := by
    apply (cancel_mono (L.map i₀)).1
    calc
      (β ≫ α) ≫ L.map i₀ = L.map m ≫ L.map j₀ := (Category.assoc _ _ _).trans hEnd
      _ = (L.map m ≫ s) ≫ L.map i₀ := by
        simp only [s, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
  have hIso : IsIso (L.map n) := by
    refine ⟨⟨s ≫ β, ?_, ?_⟩⟩
    · calc
        L.map n ≫ (s ≫ β) = (α ≫ L.map m) ≫ (s ≫ β) :=
          congrArg (· ≫ s ≫ β) hα.symm
        _ = α ≫ (L.map m ≫ s) ≫ β := by simp only [Category.assoc]
        _ = (α ≫ β) ≫ (α ≫ β) := by
          rw [← hβα]
          simp only [Category.assoc]
        _ = 𝟙 _ := by rw [hαβ, Category.id_comp]
    · calc
        (s ≫ β) ≫ L.map n = (s ≫ β) ≫ (α ≫ L.map m) :=
          congrArg ((s ≫ β) ≫ ·) hα.symm
        _ = s ≫ (β ≫ α) ≫ L.map m := by simp only [Category.assoc]
        _ = (s ≫ L.map m) ≫ (s ≫ L.map m) := by
          rw [hβα]
          simp only [Category.assoc]
        _ = 𝟙 _ := by rw [hs, Category.id_comp]
  exact covariant_of_localization_iso _ hIso

end
end HigherToposTheory.PresentableCorepresentability
