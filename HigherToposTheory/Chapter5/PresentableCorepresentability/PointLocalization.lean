module

import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.CovariantLimitRestriction
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# Point arrows in the covariant localization
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private abbrev W (A : SSet.{u}) := covariantHEquivalences A

private abbrev LC (A : SSet.{u}) := (W A).Q

private abbrev edgeStart : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private abbrev edgeEnd : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

private abbrev overCompose {D X A : SSet.{u}} (a : D ⟶ X) (b : X ⟶ A) :
    Over.mk (a ≫ b) ⟶ Over.mk b := Over.homMk a rfl

private theorem overCompose_covariant {D X A : SSet.{u}} (a : D ⟶ X) (b : X ⟶ A)
    (ha : leftAnodyneExtensions a) :
    W A (overCompose a b) :=
  covariantHEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 ha)

private theorem edgeStart_covariant {A : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ A)
    {a : (Δ[0] : SSet.{u}) ⟶ A} (ha : edgeStart ≫ e = a) :
    W A (Over.homMk edgeStart ha : Over.mk a ⟶ Over.mk e) := by
  subst a
  exact overCompose_covariant edgeStart e leftAnodyneExtensions_initialEndpoint

private def pointAction {A : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ A)
    {a b : (Δ[0] : SSet.{u}) ⟶ A} (ha : edgeStart ≫ e = a) (hb : edgeEnd ≫ e = b) :
    (LC A).obj (Over.mk b) ⟶ (LC A).obj (Over.mk a) :=
  let s : Over.mk a ⟶ Over.mk e := Over.homMk edgeStart ha
  let t : Over.mk b ⟶ Over.mk e := Over.homMk edgeEnd hb
  let : IsIso ((LC A).map s) := Localization.inverts (LC A) _ _ (edgeStart_covariant e ha)
  (LC A).map t ≫ inv ((LC A).map s)

private theorem pointAction_to_object {X A : SSet.{u}}
    (p : X ⟶ A) (e : (Δ[1] : SSet.{u}) ⟶ X)
    {a b : (Δ[0] : SSet.{u}) ⟶ X} (ha : edgeStart ≫ e = a) (hb : edgeEnd ≫ e = b) :
    pointAction (e ≫ p) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ha))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hb)) ≫
      (LC A).map (overCompose a p) = (LC A).map (overCompose b p) := by
  let L := LC A
  let ea : Over.mk (a ≫ p) ⟶ Over.mk (e ≫ p) :=
    Over.homMk edgeStart ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ha))
  let eb : Over.mk (b ≫ p) ⟶ Over.mk (e ≫ p) :=
    Over.homMk edgeEnd ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hb))
  let : IsIso (L.map ea) := Localization.inverts L _ _ (edgeStart_covariant (e ≫ p) ea.w)
  have h₁ : ea ≫ overCompose e p = overCompose a p := Over.OverMorphism.ext ha
  have h₂ : eb ≫ overCompose e p = overCompose b p := Over.OverMorphism.ext hb
  change (L.map eb ≫ inv (L.map ea)) ≫ L.map (overCompose a p) = L.map (overCompose b p)
  rw [Category.assoc, ← h₁, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp, h₂]

private theorem pointAction_id {A : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ A)
    (ha : edgeStart ≫ stdSimplex.σ (0 : Fin 1) ≫ a = a)
    (hb : edgeEnd ≫ stdSimplex.σ (0 : Fin 1) ≫ a = a) :
    pointAction (stdSimplex.σ (0 : Fin 1) ≫ a) ha hb = 𝟙 _ := by
  have h₀ : edgeStart ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : edgeEnd ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let L := LC A
  let e : (Δ[1] : SSet.{u}) ⟶ A := stdSimplex.σ (0 : Fin 1) ≫ a
  let ea : Over.mk a ⟶ Over.mk e := Over.homMk edgeStart ha
  let eb : Over.mk a ⟶ Over.mk e := Over.homMk edgeEnd hb
  let d : Over.mk e ⟶ Over.mk a := overCompose (stdSimplex.σ 0) a
  let : IsIso (L.map ea) := Localization.inverts L _ _ (edgeStart_covariant e ha)
  have hs : L.map ea ≫ L.map d = 𝟙 _ := by
    rw [← L.map_comp, show ea ≫ d = 𝟙 (Over.mk a) from Over.OverMorphism.ext h₀,
      L.map_id]
  have ht : L.map eb ≫ L.map d = 𝟙 _ := by
    rw [← L.map_comp, show eb ≫ d = 𝟙 (Over.mk a) from Over.OverMorphism.ext h₁,
      L.map_id]
  have hd : L.map d = inv (L.map ea) := by
    apply (cancel_epi (L.map ea)).1
    rw [hs, IsIso.hom_inv_id]
  change L.map eb ≫ inv (L.map ea) = _
  rwa [← hd]

private theorem pointAction_triangle {X A : SSet.{u}} (p : X ⟶ A)
    {a b c : (Δ[0] : SSet.{u}) ⟶ X} (ha : leftAnodyneExtensions a)
    {e₀₁ e₁₂ e₀₂ : (Δ[1] : SSet.{u}) ⟶ X}
    (h₀₁₀ : edgeStart ≫ e₀₁ = a) (h₀₁₁ : edgeEnd ≫ e₀₁ = b)
    (h₁₂₁ : edgeStart ≫ e₁₂ = b) (h₁₂₂ : edgeEnd ≫ e₁₂ = c)
    (h₀₂₀ : edgeStart ≫ e₀₂ = a) (h₀₂₂ : edgeEnd ≫ e₀₂ = c) :
    pointAction (e₁₂ ≫ p) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₁₂₁))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₁₂₂)) ≫
    pointAction (e₀₁ ≫ p) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₀₁₀))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₀₁₁)) =
    pointAction (e₀₂ ≫ p) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₀₂₀))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₀₂₂)) := by
  let L := LC A
  let m := overCompose a p
  let : IsIso (L.map m) := Localization.inverts L _ _ (overCompose_covariant a p ha)
  apply (cancel_mono (L.map m)).1
  rw [Category.assoc, pointAction_to_object p e₀₁ h₀₁₀ h₀₁₁,
    pointAction_to_object p e₁₂ h₁₂₁ h₁₂₂, pointAction_to_object p e₀₂ h₀₂₀ h₀₂₂]

private theorem pointAction_into {X A : SSet.{u}}
    (q : X ⟶ A) (e : (Δ[1] : SSet.{u}) ⟶ X)
    {v w : (Δ[0] : SSet.{u}) ⟶ X} (h0 : edgeStart ≫ e = v) (h1 : edgeEnd ≫ e = w)
    {a b : (Δ[0] : SSet.{u}) ⟶ A} (hv : v ≫ q = a) (hw : w ≫ q = b)
    {f : (Δ[1] : SSet.{u}) ⟶ A} (hef : e ≫ q = f) (ha : edgeStart ≫ f = a)
    (hb : edgeEnd ≫ f = b) :
    pointAction f ha hb ≫ (LC A).map (Over.homMk v hv : Over.mk a ⟶ Over.mk q) =
      (LC A).map (Over.homMk w hw : Over.mk b ⟶ Over.mk q) := by
  let L := LC A
  let s : Over.mk a ⟶ Over.mk f := Over.homMk edgeStart ha
  let t : Over.mk b ⟶ Over.mk f := Over.homMk edgeEnd hb
  let m : Over.mk f ⟶ Over.mk q := Over.homMk e hef
  let : IsIso (L.map s) := Localization.inverts L _ _ (edgeStart_covariant f ha)
  have h₁ : s ≫ m = (Over.homMk v hv : Over.mk a ⟶ Over.mk q) := Over.OverMorphism.ext h0
  have h₂ : t ≫ m = (Over.homMk w hw : Over.mk b ⟶ Over.mk q) := Over.OverMorphism.ext h1
  change (L.map t ≫ inv (L.map s)) ≫ _ = _
  rw [Category.assoc, ← h₁, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp, h₂]

private abbrev nervePointOver {D : Type v} [Category.{u} D] {A : SSet.{max u v}}
    (p : nerve D ⟶ A) (x : D) := NerveSimplices.point x ≫ p

private def nervePointAction {D : Type v} [Category.{u} D] {A : SSet.{max u v}}
    (p : nerve D ⟶ A) {x y : D} (f : x ⟶ y) :
    (LC A).obj (Over.mk (nervePointOver p y)) ⟶ (LC A).obj (Over.mk (nervePointOver p x)) :=
  pointAction (NerveSimplices.edge f ≫ p)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (NerveSimplices.edge_source f)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (NerveSimplices.edge_target f)))

private theorem nervePointAction_comp {D : Type v} [Category.{u} D] {A : SSet.{max u v}}
    (p : nerve D ⟶ A) {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
    nervePointAction p g ≫ nervePointAction p f = nervePointAction p (f ≫ g) := by
  let L := LC A
  let e01 : (Δ[1] : SSet.{max u v}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)
  let e12 : (Δ[1] : SSet.{max u v}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)
  let e02 : (Δ[1] : SSet.{max u v}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)
  let v0 := edgeStart ≫ e01
  let v1 := edgeEnd ≫ e01
  let v2 := edgeEnd ≫ e12
  let q := NerveSimplices.triangle f g ≫ p
  have he01 : e01 ≫ q = NerveSimplices.edge f ≫ p := by
    rw [← Category.assoc, NerveSimplices.triangle_face01]
  have he12 : e12 ≫ q = NerveSimplices.edge g ≫ p := by
    rw [← Category.assoc, NerveSimplices.triangle_face12]
  have he02 : e02 ≫ q = NerveSimplices.edge (f ≫ g) ≫ p := by
    rw [← Category.assoc, NerveSimplices.triangle_face02]
  have hs12 : edgeStart ≫ e12 = v1 := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    decide
  have hs02 : edgeStart ≫ e02 = v0 := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    decide
  have ht02 : edgeEnd ≫ e02 = v2 := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have hv0 : v0 ≫ q = nervePointOver p x := by
    rw [Category.assoc, he01, ← Category.assoc, NerveSimplices.edge_source]
  have hv1 : v1 ≫ q = nervePointOver p y := by
    rw [Category.assoc, he01, ← Category.assoc, NerveSimplices.edge_target]
  have hv2 : v2 ≫ q = nervePointOver p z := by
    rw [Category.assoc, he12, ← Category.assoc, NerveSimplices.edge_target]
  let m0 : Over.mk (nervePointOver p x) ⟶ Over.mk q := Over.homMk v0 hv0
  let m1 : Over.mk (nervePointOver p y) ⟶ Over.mk q := Over.homMk v1 hv1
  let m2 : Over.mk (nervePointOver p z) ⟶ Over.mk q := Over.homMk v2 hv2
  have hv0a : leftAnodyneExtensions v0 := by
    let a : (Δ[0] : SSet.{max u v}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    have hv : v0 = a := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
      rw [← Functor.map_comp]
      congr 1
      decide
    rw [hv]
    exact leftAnodyneExtensions_initialVertex 2
  let : IsIso (L.map m0) := Localization.inverts L _ _
    (covariantHEquivalences_of_isLeftAnodyne m0 ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hv0a))
  have h01 : nervePointAction p f ≫ L.map m0 = L.map m1 :=
    pointAction_into q e01 rfl rfl hv0 hv1 he01 _ _
  have h12 : nervePointAction p g ≫ L.map m1 = L.map m2 :=
    pointAction_into q e12 hs12 rfl hv1 hv2 he12 _ _
  have h02 : nervePointAction p (f ≫ g) ≫ L.map m0 = L.map m2 :=
    pointAction_into q e02 hs02 ht02 hv0 hv2 he02 _ _
  apply (cancel_mono (L.map m0)).1
  rw [Category.assoc, h01, h12, h02]

private theorem pointAction_congr {A : SSet.{u}} {e e' : (Δ[1] : SSet.{u}) ⟶ A}
    {a b : (Δ[0] : SSet.{u}) ⟶ A} (h : e = e')
    (ha : edgeStart ≫ e = a) (hb : edgeEnd ≫ e = b) :
    pointAction e ha hb = pointAction e'
      ((congrArg (edgeStart ≫ ·) h).symm.trans ha)
      ((congrArg (edgeEnd ≫ ·) h).symm.trans hb) := by
  subst e'
  rfl

private theorem nervePointAction_id {D : Type v} [Category.{u} D] {A : SSet.{max u v}}
    (p : nerve D ⟶ A) (x : D) :
    nervePointAction p (𝟙 x) = 𝟙 _ := by
  have he : NerveSimplices.edge (𝟙 x) = stdSimplex.σ (0 : Fin 1) ≫ NerveSimplices.point x := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_σ_comp]
    change ComposableArrows.mk₁ (𝟙 x) = (nerve D).σ 0 (ComposableArrows.mk₀ x)
    exact (nerve.σ₀_mk₀_eq x).symm
  have eq : NerveSimplices.edge (𝟙 x) ≫ p = stdSimplex.σ (0 : Fin 1) ≫ nervePointOver p x := by
    rw [he, Category.assoc]
  change pointAction (NerveSimplices.edge (𝟙 x) ≫ p) _ _ = _
  rw [pointAction_congr eq]
  exact pointAction_id _ _ _

private theorem covariant_of_localization_iso {A : SSet.{u}} {P Q : Over A}
    (f : P ⟶ Q) (hf : IsIso ((LC A).map f)) : W A f := by
  apply (CovariantLimitRestriction.covariantHEquivalences_iff_isSectionEquivalence f).2
  intro E p hp
  let G := CovariantLimitRestriction.sectionClassFunctor p
  let F := G.rightOp
  have h : (W A).IsInvertedBy F := fun X Y g hg ↦ by
    change IsIso (G.map g.op).op
    exact (isIso_op_iff _).2
      ((CovariantLimitRestriction.covariantHEquivalences_iff_isSectionEquivalence g).1 hg p hp)
  let L := LC A
  let R := Localization.lift F h L
  let e := Localization.fac F h L
  let : IsIso (L.map f) := hf
  have he : R.map (L.map f) ≫ e.hom.app Q = e.hom.app P ≫ F.map f := e.hom.naturality f
  have hComp : IsIso (e.hom.app P ≫ F.map f) := he ▸ IsIso.comp_isIso
  have hF := IsIso.of_isIso_comp_left (e.hom.app P) (F.map f)
  exact (isIso_op_iff (G.map f.op)).1 hF


end
end HigherToposTheory.PresentableCorepresentability
