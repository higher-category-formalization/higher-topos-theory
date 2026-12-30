module

import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SliceGraph

/-!
# Terminal point of the Beck–Chevalley mate for the strict slice pushout model

HTT Theorem 6.3.5.13 groupoid case `(b″)`, April 2017, printed pp. 623–626 (specifically p. 625),
following Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839 (`groupoid13.md` §1) for the
terminal shift and Beck–Chevalley mate orientation.

Using the strict pushout model of HTT Remark 6.3.5.8 from `exists_isPushoutSquare_slice`
(retaining `w : f.inverseImage ≫ ρ.inverseImage = i ≫ k`, `htα`, and `hkα`), we show that for
any lifted unit `η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i` over `η` and any
counit `c` for `θ`, the composite of `k(η'_o)` followed by `sliceProj (f*(U))` and `c` at
`f*(sliceProj U (t o))` is an isomorphism in the homotopy category.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open SliceClassification EtaleTransition

noncomputable section

private theorem homMk_ofEq {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
        homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha; subst hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext rfl)

private theorem homMk_homEdge_congr {K C : SSet.{u}} {F G : K ⟶ C}
    (H : SSet.Homotopy F G) {x y : K _⦋0⦌} (h : x = y) :
    homMk (homEdge H x) =
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) z)) h) ≫
        homMk (homEdge H y) ≫
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (G.app (op ⦋0⦌) z)) h.symm) := by
  subst h
  simp

private theorem map_src_eq {C D : SSet.{u}} {F : C ⟶ D}
    {x y : C _⦋0⦌} {a b : D _⦋0⦌} (e₁ : Edge x y) (e₂ : Edge a b)
    (h : F.app (op ⦋1⦌) e₁.edge = e₂.edge) :
    F.app (op ⦋0⦌) x = a :=
  (e₁.map F).src_eq.symm.trans ((congrArg (D.δ 1) h).trans e₂.src_eq)

/-- Rewrite the composite functor `((t ≫ sliceProj U) ≫ i) ≫ k ≫ sliceProj (f*(U))` using
`← w` so that `w` stays part of the mate composite. -/
private theorem mateFunctor_eq
    {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    {ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y}
    {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U}
    {k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)}
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) :
    ((t ≫ sliceProj U) ≫ i) ≫ k ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U) =
      (t ≫ sliceProj U ≫ f.inverseImage) ≫
        (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)) := by
  rw [Category.assoc (t ≫ sliceProj U), ← Category.assoc i k, ← w]
  simp only [Category.assoc]

/-- The first half of the mate composite as a homotopy on `M`, keeping `w` in the target
endpoint by rewriting `(t ≫ sliceProj U) ≫ i ≫ k` with `← w`. -/
private def mateUnitHomotopy
    {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    {ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y}
    {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U}
    {k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)}
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i) :
    SSet.Homotopy (k ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U))
      ((t ≫ sliceProj U ≫ f.inverseImage) ≫
        (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U))) where
  h := η'.h ≫ k ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)
  h₀ := by
    change SSet.ι₀ ≫ _ = k ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)
    rw [← Category.assoc, η'.h₀, Category.id_comp]
  h₁ := by
    change SSet.ι₁ ≫ _ = (t ≫ sliceProj U ≫ f.inverseImage) ≫
      (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U))
    rw [← Category.assoc, η'.h₁, mateFunctor_eq f w]
  rel := ((SSet.Subcomplex.isInitialBot (X := M)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _

/-- The target of `sliceProj (f*(U)) (k (η'_o))` agrees with the source of the counit `c` at
`f*(sliceProj U (t o))` by evaluating `mateFunctor_eq` (rewriting with `← w`) at `o`. -/
private theorem matePoint_target_eq
    {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    {ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y}
    {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U}
    {k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)}
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) (o : M _⦋0⦌) :
    (sliceProj (f.inverseImage.app (op ⦋0⦌) U)).app (op ⦋0⦌)
        (k.app (op ⦋0⦌) (((t ≫ sliceProj U) ≫ i).app (op ⦋0⦌) o)) =
      (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)).app (op ⦋0⦌)
        (f.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o))) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (mateFunctor_eq f w) (op ⦋0⦌)) o

private theorem homEdge_mateUnitHomotopy
    {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    {ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y}
    {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U}
    {k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)}
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i) (o : M _⦋0⦌) :
    homEdge (mateUnitHomotopy f w η') o =
      (((homEdge η' o).map k).map (sliceProj (f.inverseImage.app (op ⦋0⦌) U))).ofEq
        rfl (matePoint_target_eq f w o) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  change lift (SSet.const o) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      η'.h ≫ k ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U) =
    SSet.yonedaEquiv.symm
      ((((homEdge η' o).map k).map (sliceProj (f.inverseImage.app (op ⦋0⦌) U))).edge)
  rw [← Category.assoc, ← homEdge_yoneda, ← Category.assoc,
    SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  rfl

section StrictModel

variable {X Y : SSet.{u + 1}}
  (f : GeometricMorphism.{u, u + 1} Y X)
  {U : X _⦋0⦌}
  [(sliceOver U).Quasicategory]
  [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory]
  (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
  (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage)
  (ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y)
  (θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage)
  {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U}
  {k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)}

omit [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory] in
/-- Since `t : M ⟶ sliceOver U` is a trivial Kan fibration (hence fully faithful on homotopy
categories), the lifted unit component `η'_o` agrees with the marked edge `α` up to homotopy, so
`k` sends `η'_o` to the marked `θ`-component `sliceUnitSection θ` up to homotopy. -/
private theorem map_k_homEdge_eq_sliceUnitSection
    (ht : trivialKanFibrations t)
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    {o : M _⦋0⦌} (α : Edge o (i.app (op ⦋0⦌) U))
    (htα : t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge)
    (hkα : k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i)
    (hη' : η'.h ≫ t = (t ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h) :
    ∃ (hsrc : k.app (op ⦋0⦌) o = sliceOne (f.inverseImage.app (op ⦋0⦌) U))
      (htgt : k.app (op ⦋0⦌) (((t ≫ sliceProj U) ≫ i).app (op ⦋0⦌) o) =
        ρ.inverseImage.app (op ⦋0⦌) (f.inverseImage.app (op ⦋0⦌) U)),
      homMk (((homEdge η' o).map k).ofEq hsrc htgt) = homMk (sliceUnitSection θ) := by
  have hto : t.app (op ⦋0⦌) o = sliceOne U := map_src_eq α (sliceUnitSection η) htα
  have hproj : (t ≫ sliceProj U).app (op ⦋0⦌) o = U := by
    change (sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o) = U
    rw [hto]
    exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)
  have htargetM : ((t ≫ sliceProj U) ≫ i).app (op ⦋0⦌) o = i.app (op ⦋0⦌) U :=
    congrArg (i.app (op ⦋0⦌)) hproj
  let e₁ : Edge o (i.app (op ⦋0⦌) U) := (homEdge η' o).ofEq rfl htargetM
  have he_t : e₁.map t = α.map t := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (t.app (op ⦋1⦌) (homEdge η' o).edge) =
      SSet.yonedaEquiv.symm (t.app (op ⦋1⦌) α.edge)
    rw [htα, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc, hη']
    refine (vertexEvaluation_whiskerRight o t η.h).trans ?_
    refine (homEdge_yoneda η (t.app (op ⦋0⦌) o)).symm.trans ?_
    change SSet.yonedaEquiv.symm (homEdge η (t.app (op ⦋0⦌) o)).edge =
      SSet.yonedaEquiv.symm (homEdge η (sliceOne U)).edge
    rw [hto]
  have htl : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp t := by
    rw [SSet.rlp_monomorphisms]
    exact ht
  have : M.Quasicategory :=
    have : InnerFibration t := (innerFibration_iff t).2 fun _ _ a ha ↦ htl a (by
      obtain ⟨_, _, _⟩ := ha
      exact MorphismProperty.monomorphisms.infer_property _)
    quasicategory_of_innerFibration t
  have htc : categoricalEquivalences t := categoricalEquivalence_of_rlp_monomorphisms htl
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences t
    htc).isEquivalence_mapHomotopyCategory
  have hη'α : homMk e₁ = homMk α := by
    apply (mapHomotopyCategory t).map_injective
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, he_t]
  have hk_eq : homMk (e₁.map k) = homMk (α.map k) := by
    have h := congrArg (mapHomotopyCategory k).map hη'α
    rwa [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
  have hsrc : k.app (op ⦋0⦌) o = sliceOne (f.inverseImage.app (op ⦋0⦌) U) :=
    map_src_eq α (sliceUnitSection θ) hkα
  have hki : k.app (op ⦋0⦌) (i.app (op ⦋0⦌) U) =
      ρ.inverseImage.app (op ⦋0⦌) (f.inverseImage.app (op ⦋0⦌) U) := by
    change (i ≫ k).app (op ⦋0⦌) U = (f.inverseImage ≫ ρ.inverseImage).app (op ⦋0⦌) U
    rw [← w]
  have htgt : k.app (op ⦋0⦌) (((t ≫ sliceProj U) ≫ i).app (op ⦋0⦌) o) =
      ρ.inverseImage.app (op ⦋0⦌) (f.inverseImage.app (op ⦋0⦌) U) :=
    (congrArg (k.app (op ⦋0⦌)) htargetM).trans hki
  refine ⟨hsrc, htgt, ?_⟩
  have hof : (((homEdge η' o).map k).ofEq hsrc htgt) = (e₁.map k).ofEq hsrc hki :=
    Edge.ext rfl
  rw [hof, homMk_ofEq, hk_eq, ← homMk_ofEq (α.map k) hsrc hki]
  exact congrArg homMk (Edge.ext hkα)

/-- Terminal point of the Beck–Chevalley mate for the strict slice pushout model:
the composite of `k(η'_o)` followed by `sliceProj (f*(U))` and the counit `c` at
`f*(sliceProj U (t o))` (using `← w` to identify the middle endpoint) equals the canonical
endpoint transport `eqToHom` and is therefore an isomorphism in `Y.HomotopyCategory`. -/
private theorem matePoint_eq_eqToHom
    [Y.Quasicategory]
    (hθ : θ.IsUnit)
    (ht : trivialKanFibrations t)
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    {o : M _⦋0⦌} (α : Edge o (i.app (op ⦋0⦌) U))
    (htα : t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge)
    (hkα : k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i)
    (hη' : η'.h ≫ t = (t ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h)
    (c : SSet.Homotopy (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)) (𝟙 Y))
    (hc : natTransHom c = hθ.counit) :
    ∃ hEnd :
      (sliceProj (f.inverseImage.app (op ⦋0⦌) U)).app (op ⦋0⦌) (k.app (op ⦋0⦌) o) =
        f.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o)),
      (homMk (((homEdge η' o).map k).map (sliceProj (f.inverseImage.app (op ⦋0⦌) U))) ≫
          eqToHom (congrArg HomotopyCategory.mk (matePoint_target_eq f w o)) ≫
          homMk (homEdge c
            (f.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o)))) :
        HomotopyCategory.mk
            ((sliceProj (f.inverseImage.app (op ⦋0⦌) U)).app (op ⦋0⦌) (k.app (op ⦋0⦌) o)) ⟶
          HomotopyCategory.mk
            (f.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o)))) =
        eqToHom (congrArg HomotopyCategory.mk hEnd) := by
  let V := f.inverseImage.app (op ⦋0⦌) U
  let W := f.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o))
  obtain ⟨hsrc, htgt, hmap⟩ :=
    map_k_homEdge_eq_sliceUnitSection f π η ρ θ ht w α htα hkα η' hη'
  have hto : t.app (op ⦋0⦌) o = sliceOne U := map_src_eq α (sliceUnitSection η) htα
  have hprojU : (sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o) = U := by
    rw [hto]
    exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)
  have hprojV : (sliceProj V).app (op ⦋0⦌) (sliceOne V) = V :=
    simplicialOvercategoryProjection_overcategoryVertex (Edge.id V)
  have hW : W = (sliceProj V).app (op ⦋0⦌) (sliceOne V) :=
    (congrArg (f.inverseImage.app (op ⦋0⦌)) hprojU).trans hprojV.symm
  have hEnd : (sliceProj V).app (op ⦋0⦌) (k.app (op ⦋0⦌) o) = W :=
    (congrArg ((sliceProj V).app (op ⦋0⦌)) hsrc).trans hW.symm
  refine ⟨hEnd, ?_⟩
  have hunit : homMk ((homEdge η' o).map k) =
      eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
        homMk (homEdge θ (sliceOne V)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((congrArg (ρ.inverseImage.app (op ⦋0⦌)) hprojV).trans htgt.symm)) := by
    rw [homMk_ofEq] at hmap
    have hθ_sec : homMk (sliceUnitSection θ) =
        homMk (homEdge θ (sliceOne V)) ≫
          eqToHom (congrArg HomotopyCategory.mk (congrArg (ρ.inverseImage.app (op ⦋0⦌)) hprojV)) := by
      unfold sliceUnitSection
      rw [homMk_ofEq, eqToHom_refl, Category.id_comp]
    rw [hθ_sec] at hmap
    calc
      homMk ((homEdge η' o).map k)
        = eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
            (eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
              homMk ((homEdge η' o).map k) ≫ eqToHom (congrArg HomotopyCategory.mk htgt)) ≫
            eqToHom (congrArg HomotopyCategory.mk htgt.symm) := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      _ = eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
            (homMk (homEdge θ (sliceOne V)) ≫
              eqToHom (congrArg HomotopyCategory.mk (congrArg (ρ.inverseImage.app (op ⦋0⦌)) hprojV))) ≫
            eqToHom (congrArg HomotopyCategory.mk htgt.symm) := by rw [hmap]
      _ = _ := by simp only [Category.assoc, eqToHom_trans]
  have hunit_proj :
      homMk (((homEdge η' o).map k).map (sliceProj V)) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((sliceProj V).app (op ⦋0⦌) z)) hsrc) ≫
          homMk ((homEdge θ (sliceOne V)).map (sliceProj V)) ≫
          eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((sliceProj V).app (op ⦋0⦌) z))
            ((congrArg (ρ.inverseImage.app (op ⦋0⦌)) hprojV).trans htgt.symm)) := by
    have h := congrArg (mapHomotopyCategory (sliceProj V)).map hunit
    rw [Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk, eqToHom_map, eqToHom_map] at h
    exact h
  have hc_eq : homMk (homEdge c W) =
      eqToHom (congrArg
          (fun z ↦ HomotopyCategory.mk ((ρ.inverseImage ≫ sliceProj V).app (op ⦋0⦌) z)) hW) ≫
        homMk (homEdge c ((sliceProj V).app (op ⦋0⦌) (sliceOne V))) ≫
        eqToHom (congrArg HomotopyCategory.mk hW.symm) :=
    homMk_homEdge_congr c hW
  have hgraph := (sliceUnitGraph θ hθ c hc (sliceOne V)).1
  rw [hunit_proj, hc_eq]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans,
    ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
    ← Category.assoc (homMk ((homEdge θ (sliceOne V)).map (sliceProj V))), hgraph,
    Category.id_comp, eqToHom_trans]

/-- Terminal point of the Beck–Chevalley mate is an isomorphism in `Y.HomotopyCategory`. -/
private theorem isIso_matePoint
    [Y.Quasicategory]
    (hθ : θ.IsUnit)
    (ht : trivialKanFibrations t)
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    {o : M _⦋0⦌} (α : Edge o (i.app (op ⦋0⦌) U))
    (htα : t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge)
    (hkα : k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i)
    (hη' : η'.h ≫ t = (t ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h)
    (c : SSet.Homotopy (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)) (𝟙 Y))
    (hc : natTransHom c = hθ.counit) :
    IsIso (homMk (((homEdge η' o).map k).map (sliceProj (f.inverseImage.app (op ⦋0⦌) U))) ≫
      eqToHom (congrArg HomotopyCategory.mk (matePoint_target_eq f w o)) ≫
      homMk (homEdge c
        (f.inverseImage.app (op ⦋0⦌) ((sliceProj U).app (op ⦋0⦌) (t.app (op ⦋0⦌) o))))) := by
  obtain ⟨_, heq⟩ := matePoint_eq_eqToHom f π η ρ θ hθ ht w α htα hkα η' hη' c hc
  rw [heq]
  infer_instance

/-- Same terminal-point isomorphism written directly with `mateUnitHomotopy` (keeping `w` inside
the homotopy endpoint so the composite in `Y.HomotopyCategory` needs no middle `eqToHom`). -/
private theorem isIso_matePoint_homotopy
    [Y.Quasicategory]
    (hθ : θ.IsUnit)
    (ht : trivialKanFibrations t)
    (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k)
    {o : M _⦋0⦌} (α : Edge o (i.app (op ⦋0⦌) U))
    (htα : t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge)
    (hkα : k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i)
    (hη' : η'.h ≫ t = (t ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h)
    (c : SSet.Homotopy (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)) (𝟙 Y))
    (hc : natTransHom c = hθ.counit) :
    IsIso (homMk (homEdge (mateUnitHomotopy f w η') o) ≫
      homMk (homEdge (homotopyPrecomp (t ≫ sliceProj U ≫ f.inverseImage) c) o)) := by
  rw [homEdge_mateUnitHomotopy, homMk_ofEq, eqToHom_refl, Category.id_comp,
    homEdge_homotopyPrecomp, Category.assoc (homMk _)]
  exact isIso_matePoint f π η ρ θ hθ ht w α htα hkα η' hη' c hc

end StrictModel

/-- Witness that `exists_isPushoutSquare_slice` produces the exact strict model data consumed by
`isIso_matePoint` and `isIso_matePoint_homotopy`, retaining `w`, `hit`, `htα`, and `hkα`. -/
private theorem exists_isPushoutSquare_slice_matePoint
    {X Y : SSet.{u + 1}} [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(sliceOver U).Quasicategory]
    [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
    (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y)
    (θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ (M : SSet.{u + 1}) (hM : IsInfinityTopos.{u, u + 1} M) (i : X ⟶ M)
      (t : M ⟶ sliceOver U)
      (k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U))
      (hi : IsInverseImageFunctor i) (hk : IsInverseImageFunctor k)
      (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) (o : M _⦋0⦌) (α : Edge o (i.app (op ⦋0⦌) U)),
      Mono i ∧ trivialKanFibrations t ∧ i ≫ t = π.inverseImage ∧ IsFinal M o ∧
        t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge ∧
        k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge ∧
        IsPushoutSquare (lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
          (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
          (.of_geometricMorphism ρ) hk w) ∧
        ∀ (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i),
          η'.h ≫ t = (t ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h →
          ∀ (c : SSet.Homotopy (ρ.inverseImage ≫ sliceProj (f.inverseImage.app (op ⦋0⦌) U)) (𝟙 Y)),
            natTransHom c = hθ.counit →
            IsIso (homMk (homEdge (mateUnitHomotopy f w η') o) ≫
              homMk (homEdge (homotopyPrecomp (t ≫ sliceProj U ≫ f.inverseImage) c) o)) := by
  obtain ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo⟩ :=
    exists_isPushoutSquare_slice f π η hη ρ θ hθ
  exact ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo,
    fun η' hη' c hc ↦ isIso_matePoint_homotopy f π η ρ θ hθ ht w α htα hkα η' hη' c hc⟩


end

end HigherToposTheory.ShiftSection
