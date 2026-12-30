module

public import HigherToposTheory.Chapter6.HomotopyGroupMaps
import all HigherToposTheory.Chapter6.HomotopyGroupMaps
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import LeanFormalizations.Quasicategories.CartesianTriangleCancellation
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialJoinPushouts

/-!
# Functoriality laws for the induced maps on homotopy groups

This module establishes the identity law, the composition law, and equivalence preservation for the
induced maps `arrowConeSquareClass` and `cotensorComponentsMap` constructed in
`HigherToposTheory.Chapter6.HomotopyGroupMaps`.

Let `C` be an ∞-category with pullbacks (`IsCartesianFibration (arrowEndpoint C 1)`), let `S` be a
simplicial set with a vertex `k`, and consider limit cones `c₀, c₁, c₂` for cotensors `x ^ S`,
`y ^ S`, `z ^ S` together with `0`-truncations `σ₀, σ₁, σ₂` of their evaluations at `k`.

- **Identity law.** Over the degenerate edge `Edge.id x`, the constant cone `c₀ ≫ constArrow C`
  exhibits `arrowConeSquareClass (Edge.id x)` as the canonical constant morphism `idArrowOverId x`
  in `ArrowsOver (Edge.id x)`. By uniqueness of `truncationMap`, `cotensorComponentsMap (Edge.id x)`
  equals `homMk (idArrowOverId x t)` (`cotensorComponentsMap_id`), whose underlying arrow in
  `Fun(Δ¹, C)` is the identity morphism (`ArrowsOver.arrowMap_cotensorComponentsMap_id`).
- **Composition law.** For a 2-simplex `α : Edge.CompStruct f g h` witnessing `h ≃ g ∘ f`, we work
  in the quasicategory `ArrowsOverTriangle α := Fun(Δ¹, C) ×_C Δ²`, which receives the three edge
  fibres `ArrowsOver f`, `ArrowsOver g`, `ArrowsOver h`. Lifting along the inner-anodyne
  pushout-product of `Λ²₁ ↪ Δ²` with `S ↪ Δ⁰ ⋆ S` produces a cone over `α` in `Fun(Δ², C)` whose
  faces are cones over `f`, `g`, `h` (`exists_triangleCone_of_edgeCones`), yielding the square
  composition law (`arrowConeSquareClass_comp`). Uniqueness of morphisms factoring through a
  Cartesian edge over `Δ²` then gives the composition law for `cotensorComponentsMap` in
  `HomotopyCategory (ArrowsOverTriangle α)` (`cotensorComponentsMap_comp_law`) and in
  `HomotopyCategory (Fun(Δ¹, C))` (`ArrowsOver.arrowMap_cotensorComponentsMap_comp`).
- **Pullback-factored maps.** Factoring `cotensorComponentsMap f` through a `SlicePullback P`
  along `f` produces the morphism `cotensorComponentsPullbackMap : t₀ ⟶ f^* t₁` in
  `HomotopyCategory (C_{/x})`, satisfying the slice identity and composition laws up to the
  canonical pullback coherence isomorphisms (`cotensorComponentsPullbackMap_id`,
  `cotensorComponentsPullbackMap_comp`).
- **Equivalence preservation.** If `f : x ⟶ y` is an equivalence (`IsIso (homMk f)`), then the
  induced arrow map in `Fun(Δ¹, C)` is an isomorphism (`isIso_arrowMap_cotensorComponentsMap`),
  the pullback-factored map `t₀ ⟶ f^* t₁` is an isomorphism in `HomotopyCategory (C_{/x})`
  (`isIso_cotensorComponentsPullbackMap`), and every edge representing `cotensorComponentsMap f` is
  Cartesian over `f` (`isCartesianEdge_of_homMk_eq_cotensorComponentsMap`). In an ∞-topos, an
  equivalence therefore induces a basepoint-preserving isomorphism `πₙ(x) ≅ f^* πₙ(y)`
  (`IsInfinityTopos.exists_sphereHomotopyGroupIso_of_isIso`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.SliceClassification (exists_homMk_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Helper transport lemmas -/

private theorem homMk_ofEq_law {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (ha : a = a')
    (hb : b = b') :
    homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem mapHomotopyCategory_comp_law {A B D : SSet.{u}} (F : A ⟶ B) (G : B ⟶ D) :
    mapHomotopyCategory (F ≫ G) = mapHomotopyCategory F ⋙ mapHomotopyCategory G :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp F G)

private theorem homotopyCategoryMap_id_law {A B : SSet.{u}} (F : A ⟶ B) (a : A _⦋0⦌) :
    homotopyCategoryMap F (𝟙 (HomotopyCategory.mk a)) =
      𝟙 (HomotopyCategory.mk (F.app (op ⦋0⦌) a)) :=
  (mapHomotopyCategory F).map_id (HomotopyCategory.mk a)

private theorem homotopyCategoryMap_comp_law {A B D : SSet.{u}} (F : A ⟶ B) (G : B ⟶ D)
    {a b : A _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    homotopyCategoryMap G (homotopyCategoryMap F φ) = homotopyCategoryMap (F ≫ G) φ := by
  have h := CategoryTheory.Functor.congr_hom (mapHomotopyCategory_comp_law F G).symm φ
  change homotopyCategoryMap G (homotopyCategoryMap F φ) =
    eqToHom rfl ≫ homotopyCategoryMap (F ≫ G) φ ≫ eqToHom rfl at h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private theorem homotopyCategoryMap_comp_eq_law {A B D : SSet.{u}} {F : A ⟶ B} {G : B ⟶ D}
    {H : A ⟶ D} (hFG : F ≫ G = H) {a b : A _⦋0⦌}
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hFG (op ⦋0⦌)) a).symm) ≫
      homotopyCategoryMap G (homotopyCategoryMap F φ) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hFG (op ⦋0⦌)) b)) =
      homotopyCategoryMap H φ := by
  subst hFG
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact homotopyCategoryMap_comp_law F G φ

private theorem yonedaEquiv_symm_id_edge {C : SSet.{u}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

private theorem overcategoryArrow_arrowEndpoint_one_law {D : SSet.{u}} (z : D _⦋0⦌) :
    overcategoryArrow (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D) ≫ arrowEndpoint D 1 =
      SSet.const z := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

private theorem isEquivalenceEdge_of_edge_law {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (homMk e) := by
  let e' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))
  have h : e'.edge = e.edge := by
    dsimp only [e']
    rw [Edge.mk'_edge, Equiv.apply_symm_apply]
  exact ⟨isIso_homMk_of_edge_eq e' e h, isIso_homMk_of_edge_eq e e' h.symm⟩

private theorem isIso_homMk_of_isIso_overcategoryArrow {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v)
    (hφ : IsIso (homotopyCategoryMap (overcategoryArrow (SSet.const x)) φ)) :
    IsIso φ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  have h0 : IsIso (homMk (e.map (simplicialOvercategoryProjection (SSet.const x)))) := by
    have hcomp : ((e.map (overcategoryArrow (SSet.const x))).map (arrowEndpoint C 0)).edge =
        (e.map (simplicialOvercategoryProjection (SSet.const x))).edge := by
      have h := overcategoryArrow_source (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge
    have : IsIso (homMk (e.map (overcategoryArrow (SSet.const x)))) := by
      rwa [← homotopyCategoryMap_homMk]
    have hIso : IsIso (homMk ((e.map (overcategoryArrow (SSet.const x))).map (arrowEndpoint C 0))) := by
      rw [← homotopyCategoryMap_homMk]
      exact (mapHomotopyCategory (arrowEndpoint C 0)).map_isIso _
    exact isIso_homMk_of_edge_eq _ _ hcomp hIso
  exact isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) e h0

private theorem isIso_homMk_of_isCartesianEdge_over_isIso {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} {f : Edge x y} (hf : IsIso (homMk f))
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (e : Edge ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v))
    (he : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm e.edge ≫ ArrowsOver.toArrow f)) :
    IsIso (homMk (e.map (ArrowsOver.toArrow f))) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.yonedaEquiv.symm (e.map (ArrowsOver.toArrow f)).edge
  have hF_eq : F = SSet.yonedaEquiv.symm e.edge ≫ ArrowsOver.toArrow f :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have hF_tgt : F ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge := by
    rw [hF_eq, Category.assoc, pullback.condition]
    have h_int : SSet.yonedaEquiv.symm e.edge ≫ ArrowsOver.toInterval f = 𝟙 (Δ[1] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      · have h0 : (Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫
            ArrowsOver.toInterval f)) = stdSimplex.obj₀Equiv.symm 0 := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.δ_naturality_apply, e.src_eq]
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOver.ofSource_toInterval f) (op ⦋0⦌)) u
        exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ stdSimplex.asOrderHom r 0) h0
      · have h1 : (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫
            ArrowsOver.toInterval f)) = stdSimplex.obj₀Equiv.symm 1 := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.δ_naturality_apply, e.tgt_eq]
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOver.ofTarget_toInterval f) (op ⦋0⦌)) v
        exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ stdSimplex.asOrderHom r 0) h1
    rw [← Category.assoc, h_int, Category.id_comp]
  have hF_cart : IsCartesianEdge (arrowEndpoint C 1) F := hF_eq ▸ he
  have hF_equiv : IsEquivalenceEdge F := by
    rw [IsEquivalenceEdge,
      isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1),
      Edge.mk'_edge, Equiv.symm_apply_apply]
    refine ⟨hF_cart, ?_⟩
    have hmap : ((Edge.mk' (SSet.yonedaEquiv F)).map (arrowEndpoint C 1)).edge = f.edge := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hF_tgt, Equiv.apply_symm_apply]
    exact isIso_homMk_of_edge_eq f _ hmap.symm hf
  exact (isEquivalenceEdge_of_edge_law (e.map (ArrowsOver.toArrow f))).1 hF_equiv

/-! ### Projection of morphisms over an edge to `Fun(Δ¹, C)` -/

namespace ArrowsOver

variable {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)

theorem ofSource_toArrow_app
    (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (toArrow f).app (op ⦋0⦌) ((ofSource f).app (op ⦋0⦌) u) =
      (overcategoryArrow (SSet.const x)).app (op ⦋0⦌) u :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_toArrow f) (op ⦋0⦌)) u

theorem ofTarget_toArrow_app
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (toArrow f).app (op ⦋0⦌) ((ofTarget f).app (op ⦋0⦌) v) =
      (overcategoryArrow (SSet.const y)).app (op ⦋0⦌) v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_toArrow f) (op ⦋0⦌)) v

/-- The image of a morphism over `f` in `HomotopyCategory (Fun(Δ¹, C))`, with its endpoints
identified with the underlying arrows of the slice objects. -/
def arrowMap
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ofTarget f).app (op ⦋0⦌) v)) :
    HomotopyCategory.mk ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const y)).app (op ⦋0⦌) v) :=
  eqToHom (congrArg HomotopyCategory.mk (ofSource_toArrow_app f u).symm) ≫
    homotopyCategoryMap (toArrow f) ψ ≫
      eqToHom (congrArg HomotopyCategory.mk (ofTarget_toArrow_app f v))

theorem arrowMap_comp_ofSource
    {u₁ u₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk u₁ ⟶ HomotopyCategory.mk u₂)
    (ψ : HomotopyCategory.mk ((ofSource f).app (op ⦋0⦌) u₂) ⟶
      HomotopyCategory.mk ((ofTarget f).app (op ⦋0⦌) v)) :
    arrowMap f (homotopyCategoryMap (ofSource f) φ ≫ ψ) =
      homotopyCategoryMap (overcategoryArrow (SSet.const x)) φ ≫ arrowMap f ψ := by
  dsimp only [arrowMap]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq_law (ofSource_toArrow f) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ArrowsOver

/-! ### Identity law -/

section IdentityLaw

variable {C : SSet.{u}}

/-- The constant-arrow inclusion `C ⟶ Fun(Δ¹, C)`, sending an object `x` to `𝟙 x`. -/
def constArrow (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

/-- Both endpoints of a constant arrow are the identity on `C`. -/
theorem constArrow_comp_arrowEndpoint (C : SSet.{u}) (i : Fin 2) :
    constArrow C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [constArrow, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd]

/-- The constant arrow at a vertex `x` is `arrowVertexOfEdge (Edge.id x)`. -/
theorem constArrow_app_eq_arrowVertexOfEdge_id (x : C _⦋0⦌) :
    (constArrow C).app (op ⦋0⦌) x = arrowVertexOfEdge (Edge.id x) := by
  have h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ constArrow C =
      SSet.const (arrowVertexOfEdge (Edge.id x)) := by
    apply uncurry_injective
    rw [constArrow, ← curry_natural_left, uncurry_curry, whiskerLeft_snd,
      uncurry_const_arrowVertexOfEdge, yonedaEquiv_symm_id_edge, SSet.comp_const, SSet.comp_const]
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

/-- The constant family of degenerate squares over `Edge.id x`, mapping `C_{/x} × Δ¹` into
`ArrowsOver (Edge.id x)`. -/
def constOverId (x : C _⦋0⦌) :
    simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⊗ Δ[1] ⟶
      ArrowsOver (Edge.id x) :=
  pullback.lift (fst _ _ ≫ overcategoryArrow (SSet.const x)) (snd _ _) (by
    rw [Category.assoc, overcategoryArrow_arrowEndpoint_one_law, SSet.comp_const,
      yonedaEquiv_symm_id_edge, SSet.comp_const])

theorem ι₀_constOverId (x : C _⦋0⦌) :
    SSet.ι₀ ≫ constOverId x = ArrowsOver.ofSource (Edge.id x) := by
  apply pullback.hom_ext
  · rw [constOverId, Category.assoc, pullback.lift_fst, ← Category.assoc, SSet.ι₀_fst,
      Category.id_comp, ArrowsOver.ofSource_toArrow]
  · rw [constOverId, Category.assoc, pullback.lift_snd, SSet.ι₀_snd, ArrowsOver.ofSource_toInterval]

theorem ι₁_constOverId (x : C _⦋0⦌) :
    SSet.ι₁ ≫ constOverId x = ArrowsOver.ofTarget (Edge.id x) := by
  apply pullback.hom_ext
  · rw [constOverId, Category.assoc, pullback.lift_fst, ← Category.assoc, SSet.ι₁_fst,
      Category.id_comp, ArrowsOver.ofTarget_toArrow]
  · rw [constOverId, Category.assoc, pullback.lift_snd, SSet.ι₁_snd, ArrowsOver.ofTarget_toInterval]

/-- The canonical identity morphism over `Edge.id x` from an object `u` of `C_{/x}` to itself. -/
def idArrowOverId (x : C _⦋0⦌)
    (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Edge ((ArrowsOver.ofSource (Edge.id x)).app (op ⦋0⦌) u)
      ((ArrowsOver.ofTarget (Edge.id x)).app (op ⦋0⦌) u) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const u) (𝟙 (Δ[1] : SSet.{u})) ≫ constOverId x))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const u) (𝟙 (Δ[1] : SSet.{u})) =
          (SSet.const u : (Δ[0] : SSet.{u}) ⟶ _) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const, SSet.ι₀]
      rw [h0, Category.assoc, ι₀_constOverId, SSet.const_comp, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const u) (𝟙 (Δ[1] : SSet.{u})) =
          (SSet.const u : (Δ[0] : SSet.{u}) ⟶ _) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const, SSet.ι₁]
      rw [h1, Category.assoc, ι₁_constOverId, SSet.const_comp, SSet.yonedaEquiv_const])

theorem yonedaEquiv_symm_idArrowOverId (x : C _⦋0⦌)
    (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    SSet.yonedaEquiv.symm (idArrowOverId x u).edge =
      lift (SSet.const u) (𝟙 (Δ[1] : SSet.{u})) ≫ constOverId x :=
  Equiv.symm_apply_apply _ _

/-- The underlying arrow morphism of `idArrowOverId x u` in `Fun(Δ¹, C)` is the identity edge. -/
theorem idArrowOverId_map_toArrow (x : C _⦋0⦌)
    (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    ((idArrowOverId x u).map (ArrowsOver.toArrow (Edge.id x))).edge =
      (Edge.id ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) u)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_idArrowOverId,
    Category.assoc, constOverId, pullback.lift_fst, lift_fst_assoc, SSet.const_comp,
    yonedaEquiv_symm_id_edge]

/-- In `HomotopyCategory (Fun(Δ¹, C))`, `idArrowOverId x u` maps to the identity morphism. -/
theorem ArrowsOver.arrowMap_idArrowOverId (x : C _⦋0⦌)
    (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    ArrowsOver.arrowMap (Edge.id x) (homMk (idArrowOverId x u)) = 𝟙 _ := by
  dsimp only [ArrowsOver.arrowMap]
  rw [homotopyCategoryMap_homMk,
    ← homMk_ofEq_law _ (ArrowsOver.ofSource_toArrow_app (Edge.id x) u)
      (ArrowsOver.ofTarget_toArrow_app (Edge.id x) u)]
  have h : ((idArrowOverId x u).map (ArrowsOver.toArrow (Edge.id x))).ofEq
      (ArrowsOver.ofSource_toArrow_app (Edge.id x) u)
      (ArrowsOver.ofTarget_toArrow_app (Edge.id x) u) =
      Edge.id ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) u) := by
    apply Edge.ext
    exact idArrowOverId_map_toArrow x u
  rw [h, HomotopyCategory.homMk_id]

/-- `idArrowOverId x` is natural in morphisms of `C_{/x}` in `HomotopyCategory (ArrowsOver (Edge.id x))`. -/
theorem homMk_idArrowOverId_naturality [C.Quasicategory] (x : C _⦋0⦌)
    {u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v) :
    homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) φ ≫ homMk (idArrowOverId x v) =
      homMk (idArrowOverId x u) ≫ homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id x)) φ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e, rfl⟩ := exists_homMk_eq φ
  let E : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    SSet.yonedaEquiv.symm e.edge
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ArrowsOver (Edge.id x) :=
    lift (snd _ _ ≫ E) (fst _ _) ≫ constOverId x
  have hE₀ : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = u := by
    have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  have hE₁ : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v := by
    have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
  refine (homMk_comp_eq_of_square (s := s) ?_ ?_ ?_ ?_).symm
  · rw [yonedaEquiv_symm_idArrowOverId, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, lift_snd_assoc, E]
      rw [SSet.const_comp, hE₀]
    · simp
  · dsimp only [s]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← ι₀_constOverId, ← Category.assoc,
      ← Category.assoc]
    congr 1
  · dsimp only [s]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← ι₁_constOverId, ← Category.assoc,
      ← Category.assoc]
    congr 1
  · rw [yonedaEquiv_symm_idArrowOverId, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, lift_snd_assoc, E]
      rw [SSet.const_comp, hE₁]
    · simp

/-- `idArrowOverId x u` is a Cartesian edge over `Edge.id x`. -/
theorem isCartesianEdge_idArrowOverId [C.Quasicategory] (x : C _⦋0⦌)
    (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsCartesianEdge (ArrowsOver.toInterval (Edge.id x))
      (SSet.yonedaEquiv.symm (idArrowOverId x u).edge) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
  have heq : SSet.yonedaEquiv.symm (idArrowOverId x u).edge ≫ ArrowsOver.toArrow (Edge.id x) =
      SSet.yonedaEquiv.symm (Edge.id ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) u)).edge := by
    rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, idArrowOverId_map_toArrow]
  rw [heq]
  have hIso : IsEquivalenceEdge
      (SSet.yonedaEquiv.symm (Edge.id ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) u)).edge) :=
    (isEquivalenceEdge_of_edge_law _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
  rw [IsEquivalenceEdge,
    isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1),
    Edge.mk'_edge, Equiv.symm_apply_apply] at hIso
  exact hIso.1

/-- **Identity law for `arrowConeSquareClass`.** Over the identity edge `Edge.id x`, the induced
square for a limit cone `c` is the canonical constant square `idArrowOverId x`. -/
theorem arrowConeSquareClass_id [C.Quasicategory] {S : SSet.{u}} {x : C _⦋0⦌}
    {c : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc : simplicialJoinInr _ _ ≫ c = SSet.const x) (hlim : IsLimitDiagram c) (k : S _⦋0⦌) :
    arrowConeSquareClass (Edge.id x) hc hc hlim k =
      homMk (idArrowOverId x (cotensorEvaluation c hc k)) := by
  let q := c ≫ constArrow C
  have hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge (Edge.id x)) := by
    rw [← Category.assoc, hc, SSet.const_comp, constArrow_app_eq_arrowVertexOfEdge_id]
  have h₀ : q ≫ arrowEndpoint C 0 = c := by
    rw [Category.assoc, constArrow_comp_arrowEndpoint, Category.comp_id]
  have h₁ : q ≫ arrowEndpoint C 1 = c := by
    rw [Category.assoc, constArrow_comp_arrowEndpoint, Category.comp_id]
  rw [arrowConeSquareClass_eq (Edge.id x) hc hc hlim hlim k hq h₀ h₁]
  congr 1
  apply Edge.ext
  rw [arrowConeSquare_edge]
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_arrowSliceSquare, yonedaEquiv_symm_idArrowOverId]
  apply pullback.hom_ext
  · rw [Category.assoc, arrowSliceSquares, pullback.lift_fst, Category.assoc, constOverId,
      pullback.lift_fst, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, ← Category.assoc]
    have hv : cotensorEvaluation q hq k =
        (sliceMapOfEq (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x)).app (op ⦋0⦌)
          (cotensorEvaluation c hc k) :=
      (sliceMapOfEq_cotensorEvaluation (constArrow C) (constArrow_app_eq_arrowVertexOfEdge_id x)
        c hc hq k).symm
    have hconst : (SSet.const (cotensorEvaluation q hq k) : (Δ[1] : SSet.{u}) ⟶ _) =
        SSet.const (cotensorEvaluation c hc k) ≫
          sliceMapOfEq (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x) := by
      rw [SSet.const_comp, hv]
    have hlift : lift (SSet.const (cotensorEvaluation q hq k)) (𝟙 (Δ[1] : SSet.{u})) =
        lift (SSet.const (cotensorEvaluation c hc k)) (𝟙 (Δ[1] : SSet.{u})) ≫
          (sliceMapOfEq (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hconst]
    rw [hlift, whiskerLeft_comp, Category.assoc, arrowSliceSquaresMap]
    have hcomm : ((Δ[1] : SSet.{u}) ◁
        (sliceMapOfEq (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x) ▷ Δ[1])) ≫
        lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫
          ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁
            sliceMapOfEq (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% hcomm]
    have hun : ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁
        sliceMapOfEq (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x))) ≫
        uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge (Edge.id x))))) =
        snd _ _ ≫ uncurry (overcategoryArrow (SSet.const x)) := by
      rw [← uncurry_natural_left, ← uncurry_natural_left,
        ← overcategoryArrow_comp_ihom_map (constArrow C) x (constArrow_app_eq_arrowVertexOfEdge_id x),
        uncurry_natural_right, constArrow, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
    rw [hun, lift_snd_assoc, uncurry_natural_left, uncurry_natural_left, ← Category.assoc]
    congr 1
  · rw [Category.assoc, arrowSliceSquares, pullback.lift_snd, Category.assoc, constOverId,
      pullback.lift_snd, lift_snd, lift_snd]

/-- **Identity law for `cotensorComponentsMap`.** Over the identity edge `Edge.id x`, the induced
map on `0`-truncations is the canonical constant morphism `idArrowOverId x t`. -/
theorem cotensorComponentsMap_id [C.Quasicategory] {S : SSet.{u}} {x : C _⦋0⦌}
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc : simplicialJoinInr _ _ ≫ c = SSet.const x) (hlim : IsLimitDiagram c) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c hc k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (ht : IsTruncatedObject 0 t) :
    cotensorComponentsMap (Edge.id x) hC hc hc hlim k hσ σ ht = homMk (idArrowOverId x t) := by
  symm
  refine eq_truncationMap hC hσ σ ht _ ?_
  rw [arrowConeSquareClass_id hc hlim k]
  exact homMk_idArrowOverId_naturality x (homMk σ)

/-- **Identity law in `Fun(Δ¹, C)`.** Over `Edge.id x`, the underlying arrow morphism of
`cotensorComponentsMap` is the identity morphism in `HomotopyCategory (Fun(Δ¹, C))`. -/
theorem ArrowsOver.arrowMap_cotensorComponentsMap_id [C.Quasicategory] {S : SSet.{u}} {x : C _⦋0⦌}
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc : simplicialJoinInr _ _ ≫ c = SSet.const x) (hlim : IsLimitDiagram c) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c hc k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (ht : IsTruncatedObject 0 t) :
    ArrowsOver.arrowMap (Edge.id x)
        (cotensorComponentsMap (Edge.id x) hC hc hc hlim k hσ σ ht) = 𝟙 _ := by
  rw [cotensorComponentsMap_id hC hc hlim k hσ ht, ArrowsOver.arrowMap_idArrowOverId]

end IdentityLaw

/-! ### Cartesian lifts and fibres over standard simplices -/

section StdSimplexFibre

/-- Simplices of `Δⁿ` of dimension 2 are determined by their `δ 0` and `δ 1` faces. -/
private theorem stdSimplex_ext₂ {n : ℕ} {s t : (Δ[n] : SSet.{u}) _⦋2⦌}
    (h₀ : (Δ[n] : SSet.{u}).δ 0 s = (Δ[n] : SSet.{u}).δ 0 t)
    (h₁ : (Δ[n] : SSet.{u}).δ 1 s = (Δ[n] : SSet.{u}).δ 1 t) : s = t := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  · exact congrArg (fun r : (Δ[n] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₁
  · exact congrArg (fun r : (Δ[n] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₀
  · exact congrArg (fun r : (Δ[n] : SSet.{u}) _⦋1⦌ ↦ SSet.stdSimplex.asOrderHom r 1) h₀

/-- **Cartesian edges over a standard simplex.** Let `p : E ⟶ Δⁿ` be a map from a quasicategory
and let `g : v ⟶ v'` be a `p`-Cartesian edge. For every `w` in the fibre of `v`, postcomposition
with `g` is a bijection on homotopy category morphisms `w ⟶ v` to `w ⟶ v'`. -/
theorem bijective_comp_homMk_of_isCartesianEdge_stdSimplex {n : ℕ} {E : SSet.{u}} [E.Quasicategory]
    (p : E ⟶ Δ[n]) {w v v' : E _⦋0⦌} (g : Edge v v')
    (hg : IsCartesianEdge p (SSet.yonedaEquiv.symm g.edge))
    (hw : p.app (op ⦋0⦌) w = p.app (op ⦋0⦌) v) :
    Function.Bijective fun φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk v ↦ φ ≫ homMk g := by
  have ext₁ {a b : (Δ[n] : SSet.{u}) _⦋1⦌}
      (h₀ : (Δ[n] : SSet.{u}).δ 0 a = (Δ[n] : SSet.{u}).δ 0 b)
      (h₁ : (Δ[n] : SSet.{u}).δ 1 a = (Δ[n] : SSet.{u}).δ 1 b) : a = b := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    · exact congrArg (fun r : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₁
    · exact congrArg (fun r : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ SSet.stdSimplex.asOrderHom r 0) h₀
  constructor
  · intro φ ψ h
    obtain ⟨f, rfl⟩ := exists_homMk_eq φ
    obtain ⟨f', rfl⟩ := exists_homMk_eq ψ
    obtain ⟨k, hk⟩ := exists_homMk_eq (homMk f ≫ homMk g)
    obtain ⟨s⟩ := compStruct_of_homMk_comp_eq hk.symm
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq (h.symm.trans hk.symm)
    refine homMk_eq_of_isCartesianEdge p hg s t (stdSimplex_ext₂ ?_ ?_)
    · exact (SSet.δ_naturality_apply p 0 _).symm.trans ((congrArg _ (s.d₀.trans t.d₀.symm)).trans
        (SSet.δ_naturality_apply p 0 _))
    · exact (SSet.δ_naturality_apply p 1 _).symm.trans ((congrArg _ (s.d₁.trans t.d₁.symm)).trans
        (SSet.δ_naturality_apply p 1 _))
  · intro ψ
    obtain ⟨k, rfl⟩ := exists_homMk_eq ψ
    have hkg : p.app (op ⦋1⦌) k.edge = p.app (op ⦋1⦌) g.edge := ext₁
      ((SSet.δ_naturality_apply p 0 _).symm.trans ((congrArg _ (k.tgt_eq.trans g.tgt_eq.symm)).trans
        (SSet.δ_naturality_apply p 0 _)))
      ((SSet.δ_naturality_apply p 1 _).symm.trans (((congrArg _ k.src_eq).trans hw).trans
        ((congrArg _ g.src_eq.symm).trans (SSet.δ_naturality_apply p 1 _))))
    obtain ⟨t, ht₀, ht₁, -⟩ := exists_triangle_of_isCartesianEdge p hg
      (e := SSet.yonedaEquiv.symm k.edge)
      (by rw [g.δ_zero_yonedaEquiv_symm, k.δ_zero_yonedaEquiv_symm])
      (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hkg])
    let D : Edge w v := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
        Category.assoc, ht₁, k.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
        Category.assoc, ht₀, g.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    refine ⟨homMk D, HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv t) ?_ ?_ ?_)⟩
    · exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ht₁, Equiv.apply_symm_apply]

private theorem isFullyFaithful_of_categoricalEquivalences_law {A B : SSet.{u}} {F : A ⟶ B}
    (hF : categoricalEquivalences F) : SimplicialMap.IsFullyFaithful F :=
  (SimplicialFunctor.isFullyFaithful_iff_geometric _).2
    ((SimplicialMap.isGeometricEquivalence_iff F).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF)).1

/-- The fibre of a quasicategory over a vertex of `Δⁿ` is a full subcategory on homotopy
categories. -/
private theorem bijective_map_stdSimplexFiber_fst {n : ℕ} {M : SSet.{u}} [M.Quasicategory]
    (q : M ⟶ (Δ[n] : SSet.{u})) (i : Fin (n + 1))
    (u v : (pullback q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[n])) _⦋0⦌) :
    Function.Bijective
      (homotopyCategoryMap
        (pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[n]))
        (a := u) (b := v)) := by
  let iv : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let Qi : ObjectProperty M.HomotopyCategory :=
    fun z ↦ stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv z)) = i
  let toQ : pullback q (SSet.const iv : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ⟶
      (fullSubcategory M Qi : SSet.{u}) :=
    Subcomplex.lift (pullback.fst q (SSet.const iv)) (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := q) (g := SSet.const iv)) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
        ConcreteCategory.comp_apply] at hcond
      change stdSimplex.obj₀Equiv
        (q.app (op ⦋0⦌) ((pullback.fst q (SSet.const iv)).app (op ⦋0⦌) v)) = i
      rw [hcond]
      have hci : (SSet.const iv : (Δ[0] : SSet.{u}) ⟶ Δ[n]).app (op ⦋0⦌)
          ((pullback.snd q (SSet.const iv)).app (op ⦋0⦌) v) = iv := by
        have h1 : (pullback.snd q (SSet.const iv)).app (op ⦋0⦌) v =
            stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.ext; intro j
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        rw [h1]
        exact SSet.yonedaEquiv_const iv
      rw [hci, Equiv.apply_symm_apply])
  let fromQ : (fullSubcategory M Qi : SSet.{u}) ⟶
      pullback q (SSet.const iv : (Δ[0] : SSet.{u}) ⟶ Δ[n]) :=
    pullback.lift (fullSubcategory M Qi).ι (stdSimplex.isTerminalObj₀.from _) (by
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro j
      have hj := x.2 (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
      have hnat := congrArg (fun t ↦ t 0)
        (ConcreteCategory.congr_hom (q.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op) x.1)
      change (q.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x.1)) 0 =
        (q.app (op ⦋m⦌) x.1) j at hnat
      change (q.app (op ⦋m⦌) x.1) j = _
      rw [← hnat]
      exact hj)
  let e : pullback q (SSet.const iv : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≅
      (fullSubcategory M Qi : SSet.{u}) :=
    { hom := toQ
      inv := fromQ
      hom_inv_id := by
        apply pullback.hom_ext
        · dsimp only [toQ, fromQ]
          rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory M Qi).ι).1
        dsimp only [toQ, fromQ]
        rw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst, Category.id_comp] }
  have hcomp : e.hom ≫ (fullSubcategory M Qi).ι = pullback.fst q (SSet.const iv) := by
    dsimp only [e, toQ]
    exact Subcomplex.lift_ι _ _
  have : IsIso e.hom := e.isIso_hom
  obtain ⟨ff1⟩ :=
    (isFullyFaithful_of_categoricalEquivalences_law (categoricalEquivalences.of_isIso e.hom)).ordinary
  obtain ⟨ff2⟩ := (isFullyFaithful_fullSubcategory_ι Qi).ordinary
  have hbij : Function.Bijective
      (fun φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v ↦
        homotopyCategoryMap (fullSubcategory M Qi).ι (homotopyCategoryMap e.hom φ)) :=
    (ff2.map_bijective _ _).comp (ff1.map_bijective _ _)
  have hfn : (fun φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v ↦
      homotopyCategoryMap (fullSubcategory M Qi).ι (homotopyCategoryMap e.hom φ)) =
      (fun φ ↦
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) u)) ≫
        homotopyCategoryMap (pullback.fst q (SSet.const iv)) φ ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) v).symm)) := by
    funext φ
    rw [← homotopyCategoryMap_comp_eq_law hcomp φ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hfn] at hbij
  have hconj : Function.Bijective (fun ψ : HomotopyCategory.mk
        ((pullback.fst q (SSet.const iv)).app (op ⦋0⦌) u) ⟶
        HomotopyCategory.mk ((pullback.fst q (SSet.const iv)).app (op ⦋0⦌) v) ↦
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) u)) ≫
      ψ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) v).symm)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun ψ ↦
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) u).symm) ≫
      ψ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) v)),
      fun ψ ↦ by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id],
      fun ψ ↦ by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]⟩
  exact (Function.Bijective.of_comp_iff' hconj _).1 hbij

end StdSimplexFibre

/-! ### Arrows over a 2-simplex -/

section ArrowsOverTriangle

variable {C : SSet.{u}} {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (α : Edge.CompStruct f g h)

/-- The arrows of `C` over the 2-simplex `α : Edge.CompStruct f g h`: the pullback
`Fun(Δ¹, C) ×_C Δ²` along evaluation at the target. -/
abbrev ArrowsOverTriangle : SSet.{u} :=
  pullback (arrowEndpoint C 1) (SSet.yonedaEquiv.symm α.simplex)

namespace ArrowsOverTriangle

/-- The underlying arrow of an arrow over `α`. -/
abbrev toArrow : ArrowsOverTriangle α ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm α.simplex)

/-- The projection of the arrows over `α` to `Δ²`. -/
abbrev toTriangle : ArrowsOverTriangle α ⟶ Δ[2] :=
  pullback.snd (arrowEndpoint C 1) (SSet.yonedaEquiv.symm α.simplex)

instance [C.Quasicategory] : (ArrowsOverTriangle α).Quasicategory := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact quasicategory_of_innerFibration_stdSimplex (toTriangle α)

private theorem δ₂_comp_simplex :
    stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm α.simplex = SSet.yonedaEquiv.symm f.edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, α.d₂]

private theorem δ₀_comp_simplex :
    stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm α.simplex = SSet.yonedaEquiv.symm g.edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, α.d₀]

private theorem δ₁_comp_simplex :
    stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm α.simplex = SSet.yonedaEquiv.symm h.edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, α.d₁]

private theorem vertex₀_app_simplex :
    (SSet.yonedaEquiv.symm α.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro i; fin_cases i; rfl
  have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      SSet.yonedaEquiv.symm α.simplex = SSet.const x := by
    rw [h1, Category.assoc, δ₂_comp_simplex, SSet.const_comp, SlicePullback.edge_app_zero]
  have h3 := congrArg SSet.yonedaEquiv h2
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3

private theorem vertex₁_app_simplex :
    (SSet.yonedaEquiv.symm α.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro i; fin_cases i; rfl
  have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      SSet.yonedaEquiv.symm α.simplex = SSet.const y := by
    rw [h1, Category.assoc, δ₂_comp_simplex, SSet.const_comp, SlicePullback.edge_app_one]
  have h3 := congrArg SSet.yonedaEquiv h2
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3

private theorem vertex₂_app_simplex :
    (SSet.yonedaEquiv.symm α.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2) = z := by
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro i; fin_cases i; rfl
  have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      SSet.yonedaEquiv.symm α.simplex = SSet.const z := by
    rw [h1, Category.assoc, δ₀_comp_simplex, SSet.const_comp, SlicePullback.edge_app_one]
  have h3 := congrArg SSet.yonedaEquiv h2
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h3

/-- Inclusion of `ArrowsOver f` along the `0 → 1` face (`δ 2`) of `Δ²`. -/
def ofEdge₀₁ : ArrowsOver f ⟶ ArrowsOverTriangle α :=
  pullback.lift (ArrowsOver.toArrow f) (ArrowsOver.toInterval f ≫ stdSimplex.δ (2 : Fin 3)) (by
    rw [Category.assoc, δ₂_comp_simplex, pullback.condition])

/-- Inclusion of `ArrowsOver g` along the `1 → 2` face (`δ 0`) of `Δ²`. -/
def ofEdge₁₂ : ArrowsOver g ⟶ ArrowsOverTriangle α :=
  pullback.lift (ArrowsOver.toArrow g) (ArrowsOver.toInterval g ≫ stdSimplex.δ (0 : Fin 3)) (by
    rw [Category.assoc, δ₀_comp_simplex, pullback.condition])

/-- Inclusion of `ArrowsOver h` along the `0 → 2` face (`δ 1`) of `Δ²`. -/
def ofEdge₀₂ : ArrowsOver h ⟶ ArrowsOverTriangle α :=
  pullback.lift (ArrowsOver.toArrow h) (ArrowsOver.toInterval h ≫ stdSimplex.δ (1 : Fin 3)) (by
    rw [Category.assoc, δ₁_comp_simplex, pullback.condition])

theorem ofEdge₀₁_toArrow : ofEdge₀₁ α ≫ toArrow α = ArrowsOver.toArrow f := pullback.lift_fst _ _ _
theorem ofEdge₁₂_toArrow : ofEdge₁₂ α ≫ toArrow α = ArrowsOver.toArrow g := pullback.lift_fst _ _ _
theorem ofEdge₀₂_toArrow : ofEdge₀₂ α ≫ toArrow α = ArrowsOver.toArrow h := pullback.lift_fst _ _ _

theorem ofEdge₀₁_toTriangle :
    ofEdge₀₁ α ≫ toTriangle α = ArrowsOver.toInterval f ≫ stdSimplex.δ (2 : Fin 3) :=
  pullback.lift_snd _ _ _

theorem ofEdge₁₂_toTriangle :
    ofEdge₁₂ α ≫ toTriangle α = ArrowsOver.toInterval g ≫ stdSimplex.δ (0 : Fin 3) :=
  pullback.lift_snd _ _ _

theorem ofEdge₀₂_toTriangle :
    ofEdge₀₂ α ≫ toTriangle α = ArrowsOver.toInterval h ≫ stdSimplex.δ (1 : Fin 3) :=
  pullback.lift_snd _ _ _

/-- The slice over `x` as the fibre over vertex `0` of `Δ²`. -/
def ofVertex₀ : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
    ArrowsOverTriangle α :=
  pullback.lift (overcategoryArrow (SSet.const x)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [overcategoryArrow_arrowEndpoint_one_law, SSet.const_comp, vertex₀_app_simplex])

/-- The slice over `y` as the fibre over vertex `1` of `Δ²`. -/
def ofVertex₁ : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ⟶
    ArrowsOverTriangle α :=
  pullback.lift (overcategoryArrow (SSet.const y)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (by
    rw [overcategoryArrow_arrowEndpoint_one_law, SSet.const_comp, vertex₁_app_simplex])

/-- The slice over `z` as the fibre over vertex `2` of `Δ²`. -/
def ofVertex₂ : simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C) ⟶
    ArrowsOverTriangle α :=
  pullback.lift (overcategoryArrow (SSet.const z)) (SSet.const (stdSimplex.obj₀Equiv.symm 2)) (by
    rw [overcategoryArrow_arrowEndpoint_one_law, SSet.const_comp, vertex₂_app_simplex])

theorem ofVertex₀_toArrow : ofVertex₀ α ≫ toArrow α = overcategoryArrow (SSet.const x) :=
  pullback.lift_fst _ _ _
theorem ofVertex₁_toArrow : ofVertex₁ α ≫ toArrow α = overcategoryArrow (SSet.const y) :=
  pullback.lift_fst _ _ _
theorem ofVertex₂_toArrow : ofVertex₂ α ≫ toArrow α = overcategoryArrow (SSet.const z) :=
  pullback.lift_fst _ _ _

theorem ofVertex₀_toTriangle :
    ofVertex₀ α ≫ toTriangle α = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  pullback.lift_snd _ _ _

private theorem const_comp_δ_eq {T : SSet.{u}} (j : Fin 2) (m : Fin 3) (k : Fin 3)
    (hmk : m.succAbove j = k) :
    (SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫ stdSimplex.δ m =
      SSet.const (stdSimplex.obj₀Equiv.symm k) := by
  rw [SSet.const_comp]
  congr 1
  apply stdSimplex.ext
  intro a; fin_cases a
  exact hmk

theorem ofSource_comp_ofEdge₀₁ : ArrowsOver.ofSource f ≫ ofEdge₀₁ α = ofVertex₀ α := by
  apply pullback.hom_ext
  · rw [Category.assoc, ofEdge₀₁_toArrow, ArrowsOver.ofSource_toArrow, ofVertex₀_toArrow]
  · rw [Category.assoc, ofEdge₀₁_toTriangle, ← Category.assoc, ArrowsOver.ofSource_toInterval,
      const_comp_δ_eq 0 2 0 rfl, ofVertex₀_toTriangle]

theorem ofTarget_comp_ofEdge₀₁ : ArrowsOver.ofTarget f ≫ ofEdge₀₁ α = ofVertex₁ α := by
  apply pullback.hom_ext
  · rw [Category.assoc, ofEdge₀₁_toArrow, ArrowsOver.ofTarget_toArrow, ofVertex₁_toArrow]
  · rw [Category.assoc, ofEdge₀₁_toTriangle, ← Category.assoc, ArrowsOver.ofTarget_toInterval,
      const_comp_δ_eq 1 2 1 rfl, ofVertex₁, pullback.lift_snd]

theorem ofSource_comp_ofEdge₁₂ : ArrowsOver.ofSource g ≫ ofEdge₁₂ α = ofVertex₁ α := by
  apply pullback.hom_ext
  · rw [Category.assoc, ofEdge₁₂_toArrow, ArrowsOver.ofSource_toArrow, ofVertex₁_toArrow]
  · rw [Category.assoc, ofEdge₁₂_toTriangle, ← Category.assoc, ArrowsOver.ofSource_toInterval,
      const_comp_δ_eq 0 0 1 rfl, ofVertex₁, pullback.lift_snd]

theorem ofTarget_comp_ofEdge₁₂ : ArrowsOver.ofTarget g ≫ ofEdge₁₂ α = ofVertex₂ α := by
  apply pullback.hom_ext
  · rw [Category.assoc, ofEdge₁₂_toArrow, ArrowsOver.ofTarget_toArrow, ofVertex₂_toArrow]
  · rw [Category.assoc, ofEdge₁₂_toTriangle, ← Category.assoc, ArrowsOver.ofTarget_toInterval,
      const_comp_δ_eq 1 0 2 rfl, ofVertex₂, pullback.lift_snd]

theorem ofSource_comp_ofEdge₀₂ : ArrowsOver.ofSource h ≫ ofEdge₀₂ α = ofVertex₀ α := by
  apply pullback.hom_ext
  · rw [Category.assoc, ofEdge₀₂_toArrow, ArrowsOver.ofSource_toArrow, ofVertex₀_toArrow]
  · rw [Category.assoc, ofEdge₀₂_toTriangle, ← Category.assoc, ArrowsOver.ofSource_toInterval,
      const_comp_δ_eq 0 1 0 rfl, ofVertex₀_toTriangle]

theorem ofTarget_comp_ofEdge₀₂ : ArrowsOver.ofTarget h ≫ ofEdge₀₂ α = ofVertex₂ α := by
  apply pullback.hom_ext
  · rw [Category.assoc, ofEdge₀₂_toArrow, ArrowsOver.ofTarget_toArrow, ofVertex₂_toArrow]
  · rw [Category.assoc, ofEdge₀₂_toTriangle, ← Category.assoc, ArrowsOver.ofTarget_toInterval,
      const_comp_δ_eq 1 1 2 rfl, ofVertex₂, pullback.lift_snd]

/-- Transport a morphism of `ArrowsOver f` into `HomotopyCategory (ArrowsOverTriangle α)` with
endpoints in `ofVertex₀ α` and `ofVertex₁ α`. -/
def map₀₁ {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    HomotopyCategory.mk ((ofVertex₀ α).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ofVertex₁ α).app (op ⦋0⦌) v) :=
  eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) u).symm) ≫
    homotopyCategoryMap (ofEdge₀₁ α) φ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) v))

/-- Transport a morphism of `ArrowsOver g` into `HomotopyCategory (ArrowsOverTriangle α)` with
endpoints in `ofVertex₁ α` and `ofVertex₂ α`. -/
def map₁₂ {u : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk ((ArrowsOver.ofSource g).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget g).app (op ⦋0⦌) v)) :
    HomotopyCategory.mk ((ofVertex₁ α).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ofVertex₂ α).app (op ⦋0⦌) v) :=
  eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) u).symm) ≫
    homotopyCategoryMap (ofEdge₁₂ α) φ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) v))

/-- Transport a morphism of `ArrowsOver h` into `HomotopyCategory (ArrowsOverTriangle α)` with
endpoints in `ofVertex₀ α` and `ofVertex₂ α`. -/
def map₀₂ {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk ((ArrowsOver.ofSource h).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget h).app (op ⦋0⦌) v)) :
    HomotopyCategory.mk ((ofVertex₀ α).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ofVertex₂ α).app (op ⦋0⦌) v) :=
  eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) u).symm) ≫
    homotopyCategoryMap (ofEdge₀₂ α) φ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) v))

private theorem homotopyCategoryMap_comp_eq {A B D : SSet.{u}} {F : A ⟶ B} {G : B ⟶ D} {H : A ⟶ D}
    (hFG : F ≫ G = H) {a b : A _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hFG (op ⦋0⦌)) a).symm) ≫
      homotopyCategoryMap G (homotopyCategoryMap F φ) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hFG (op ⦋0⦌)) b)) =
      homotopyCategoryMap H φ :=
  homotopyCategoryMap_comp_eq_law hFG φ

theorem map₀₁_comp_ofSource
    {u₁ u₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk u₁ ⟶ HomotopyCategory.mk u₂)
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u₂) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    map₀₁ α (homotopyCategoryMap (ArrowsOver.ofSource f) φ ≫ ψ) =
      homotopyCategoryMap (ofVertex₀ α) φ ≫ map₀₁ α ψ := by
  dsimp only [map₀₁]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq (ofSource_comp_ofEdge₀₁ α) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem map₀₁_comp_ofTarget
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v₁ v₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v₁))
    (φ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk v₂) :
    map₀₁ α (ψ ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) φ) =
      map₀₁ α ψ ≫ homotopyCategoryMap (ofVertex₁ α) φ := by
  dsimp only [map₀₁]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq (ofTarget_comp_ofEdge₀₁ α) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem map₁₂_comp_ofSource
    {u₁ u₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk u₁ ⟶ HomotopyCategory.mk u₂)
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource g).app (op ⦋0⦌) u₂) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget g).app (op ⦋0⦌) v)) :
    map₁₂ α (homotopyCategoryMap (ArrowsOver.ofSource g) φ ≫ ψ) =
      homotopyCategoryMap (ofVertex₁ α) φ ≫ map₁₂ α ψ := by
  dsimp only [map₁₂]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq (ofSource_comp_ofEdge₁₂ α) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem map₁₂_comp_ofTarget
    {u : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v₁ v₂ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource g).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget g).app (op ⦋0⦌) v₁))
    (φ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk v₂) :
    map₁₂ α (ψ ≫ homotopyCategoryMap (ArrowsOver.ofTarget g) φ) =
      map₁₂ α ψ ≫ homotopyCategoryMap (ofVertex₂ α) φ := by
  dsimp only [map₁₂]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq (ofTarget_comp_ofEdge₁₂ α) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem map₀₂_comp_ofSource
    {u₁ u₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk u₁ ⟶ HomotopyCategory.mk u₂)
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource h).app (op ⦋0⦌) u₂) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget h).app (op ⦋0⦌) v)) :
    map₀₂ α (homotopyCategoryMap (ArrowsOver.ofSource h) φ ≫ ψ) =
      homotopyCategoryMap (ofVertex₀ α) φ ≫ map₀₂ α ψ := by
  dsimp only [map₀₂]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq (ofSource_comp_ofEdge₀₂ α) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem map₀₂_comp_ofTarget
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v₁ v₂ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource h).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget h).app (op ⦋0⦌) v₁))
    (φ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk v₂) :
    map₀₂ α (ψ ≫ homotopyCategoryMap (ArrowsOver.ofTarget h) φ) =
      map₀₂ α ψ ≫ homotopyCategoryMap (ofVertex₂ α) φ := by
  dsimp only [map₀₂]
  rw [homotopyCategoryMap_comp, ← homotopyCategoryMap_comp_eq (ofTarget_comp_ofEdge₀₂ α) φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem toArrow_map_aux {A B D : SSet.{u}} {F : A ⟶ B} {G : B ⟶ D} {H : A ⟶ D}
    (hFG : F ≫ G = H) {a b : A _⦋0⦌} {x y : D _⦋0⦌}
    (hx : H.app (op ⦋0⦌) a = x) (hy : H.app (op ⦋0⦌) b = y)
    {u v : B _⦋0⦌} (hu : F.app (op ⦋0⦌) a = u) (hv : F.app (op ⦋0⦌) b = v)
    (hux : G.app (op ⦋0⦌) u = x) (hvy : G.app (op ⦋0⦌) v = y)
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    eqToHom (congrArg HomotopyCategory.mk hux.symm) ≫
      homotopyCategoryMap G
        (eqToHom (congrArg HomotopyCategory.mk hu.symm) ≫ homotopyCategoryMap F φ ≫
          eqToHom (congrArg HomotopyCategory.mk hv)) ≫
        eqToHom (congrArg HomotopyCategory.mk hvy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homotopyCategoryMap H φ ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hFG hu hv hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact homotopyCategoryMap_comp_law F G φ

/-- Transporting along `toArrow α` recovers `ArrowsOver.arrowMap`. -/
private theorem toArrow_map₀₁
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₀_toArrow α) (op ⦋0⦌)) u).symm) ≫
      homotopyCategoryMap (toArrow α) (map₀₁ α φ) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₁_toArrow α) (op ⦋0⦌)) v)) =
      ArrowsOver.arrowMap f φ :=
  toArrow_map_aux (ofEdge₀₁_toArrow α) (ArrowsOver.ofSource_toArrow_app f u)
    (ArrowsOver.ofTarget_toArrow_app f v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₀_toArrow α) (op ⦋0⦌)) u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₁_toArrow α) (op ⦋0⦌)) v) φ

private theorem toArrow_map₁₂
    {u : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk ((ArrowsOver.ofSource g).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget g).app (op ⦋0⦌) v)) :
    eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₁_toArrow α) (op ⦋0⦌)) u).symm) ≫
      homotopyCategoryMap (toArrow α) (map₁₂ α φ) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₂_toArrow α) (op ⦋0⦌)) v)) =
      ArrowsOver.arrowMap g φ :=
  toArrow_map_aux (ofEdge₁₂_toArrow α) (ArrowsOver.ofSource_toArrow_app g u)
    (ArrowsOver.ofTarget_toArrow_app g v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₁_toArrow α) (op ⦋0⦌)) u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₂_toArrow α) (op ⦋0⦌)) v) φ

private theorem toArrow_map₀₂
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (φ : HomotopyCategory.mk ((ArrowsOver.ofSource h).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget h).app (op ⦋0⦌) v)) :
    eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₀_toArrow α) (op ⦋0⦌)) u).symm) ≫
      homotopyCategoryMap (toArrow α) (map₀₂ α φ) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₂_toArrow α) (op ⦋0⦌)) v)) =
      ArrowsOver.arrowMap h φ :=
  toArrow_map_aux (ofEdge₀₂_toArrow α) (ArrowsOver.ofSource_toArrow_app h u)
    (ArrowsOver.ofTarget_toArrow_app h v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₀_toArrow α) (op ⦋0⦌)) u)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₂_toArrow α) (op ⦋0⦌)) v) φ

/-- The slice over `x` is a full subcategory of `ArrowsOverTriangle α` on homotopy categories. -/
theorem bijective_map_ofVertex₀ [C.Quasicategory]
    (u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Function.Bijective (homotopyCategoryMap (ofVertex₀ α) (a := u) (b := v)) := by
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
      SSet.yonedaEquiv.symm α.simplex = SSet.const x := by
    rw [SSet.const_comp, vertex₀_app_simplex]
  have pb : IsPullback (pullback.fst (toTriangle α)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        toArrow α)
      (pullback.snd _ _) (arrowEndpoint C 1) (SSet.const x) := by
    rw [← hc]
    exact ((IsPullback.of_hasPullback (toTriangle α) _).flip.paste_vert
      (IsPullback.of_hasPullback (arrowEndpoint C 1) (SSet.yonedaEquiv.symm α.simplex)).flip).flip
  let J' : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      pullback (toTriangle α) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) :=
    pullback.lift (ofVertex₀ α) (stdSimplex.isTerminalObj₀.from _)
      (by rw [ofVertex₀_toTriangle, SSet.comp_const])
  have hJ' : J' ≫ pullback.fst _ _ = ofVertex₀ α := pullback.lift_fst _ _ _
  have hffJ' : SimplicialMap.IsFullyFaithful J' := by
    refine isFullyFaithful_of_categoricalEquivalences_law ?_
    have heq : J' = overcategoryToFixedTargetArrowFiber (SSet.const x) ≫ pb.isoPullback.inv := by
      rw [Iso.eq_comp_inv]
      apply pullback.hom_ext
      · rw [Category.assoc, pb.isoPullback_hom_fst, ← Category.assoc, hJ', ofVertex₀_toArrow]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [heq]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
      (categoricalEquivalences.of_isIso _)
  obtain ⟨ffJ'⟩ := hffJ'.ordinary
  have hbij : Function.Bijective
      (fun φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v ↦
        homotopyCategoryMap (pullback.fst (toTriangle α)
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]))
          (homotopyCategoryMap J' φ)) :=
    (bijective_map_stdSimplexFiber_fst (toTriangle α) 0 _ _).comp (ffJ'.map_bijective _ _)
  have hfn : (fun φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v ↦
      homotopyCategoryMap (pullback.fst (toTriangle α)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]))
        (homotopyCategoryMap J' φ)) =
      (fun φ ↦
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' (op ⦋0⦌)) u)) ≫
        homotopyCategoryMap (ofVertex₀ α) φ ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' (op ⦋0⦌)) v).symm)) := by
    funext φ
    rw [← homotopyCategoryMap_comp_eq_law hJ' φ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hfn] at hbij
  have hconj : Function.Bijective (fun ψ : HomotopyCategory.mk ((ofVertex₀ α).app (op ⦋0⦌) u) ⟶
        HomotopyCategory.mk ((ofVertex₀ α).app (op ⦋0⦌) v) ↦
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' (op ⦋0⦌)) u)) ≫
      ψ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' (op ⦋0⦌)) v).symm)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun ψ ↦
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' (op ⦋0⦌)) u).symm) ≫
      ψ ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' (op ⦋0⦌)) v)),
      fun ψ ↦ by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id],
      fun ψ ↦ by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]⟩
  exact (Function.Bijective.of_comp_iff' hconj _).1 hbij

/-- The fibre over `0 ∈ Δ²`: all objects of `ofVertex₀ α` have the same image in `Δ²`. -/
theorem ofVertex₀_app_toTriangle
    (u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (toTriangle α).app (op ⦋0⦌) ((ofVertex₀ α).app (op ⦋0⦌) u) =
      (toTriangle α).app (op ⦋0⦌) ((ofVertex₀ α).app (op ⦋0⦌) v) := by
  have h (w) : (toTriangle α).app (op ⦋0⦌) ((ofVertex₀ α).app (op ⦋0⦌) w) =
      stdSimplex.obj₀Equiv.symm 0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ofVertex₀_toTriangle α) (op ⦋0⦌)) w
  rw [h, h]

/-- Uniqueness of morphisms out of a `0`-truncation in `HomotopyCategory (ArrowsOverTriangle α)`. -/
theorem eq_of_comp_ofVertex₀ [C.Quasicategory] (hC : IsCartesianFibration (arrowEndpoint C 1))
    {u t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge u t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (ht' : IsTruncatedObject 0 t')
    {ψ₁ ψ₂ : HomotopyCategory.mk ((ofVertex₀ α).app (op ⦋0⦌) t) ⟶
      HomotopyCategory.mk ((ofVertex₂ α).app (op ⦋0⦌) t')}
    (heq : homotopyCategoryMap (ofVertex₀ α) (homMk σ) ≫ ψ₁ =
      homotopyCategoryMap (ofVertex₀ α) (homMk σ) ≫ ψ₂) :
    ψ₁ = ψ₂ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨P⟩ := nonempty_slicePullback hC h
  let K : Edge ((ofVertex₀ α).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t'))
      ((ofVertex₂ α).app (op ⦋0⦌) t') :=
    ((P.overEdge t').map (ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have hK_cart : IsCartesianEdge (toTriangle α) (SSet.yonedaEquiv.symm K.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    have he : SSet.yonedaEquiv.symm K.edge ≫ toArrow α =
        IntervalCorrespondence.intervalEdge t' ≫ P.square := by
      change SSet.yonedaEquiv.symm ((P.overEdge t').map (ofEdge₀₂ α)).edge ≫ toArrow α = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, ofEdge₀₂_toArrow,
        P.yonedaEquiv_symm_overEdge, Category.assoc, SlicePullback.overMap, pullback.lift_fst]
    rw [he]
    exact P.isCartesianEdge_square t'
  have hB (w : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t') ↦
          homotopyCategoryMap (ofVertex₀ α) χ ≫ homMk K :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (toTriangle α) K hK_cart
      (ofVertex₀_app_toTriangle α _ _)).comp (bijective_map_ofVertex₀ α w _)
  obtain ⟨χ₁, rfl⟩ := (hB t).2 ψ₁
  obtain ⟨χ₂, rfl⟩ := (hB t).2 ψ₂
  have hbij := ((isLocalizationMorphism_zero_iff_bijective _).1 hσ).2 _
    (isTruncatedObject_slicePullback_functor P ht')
  have hstep : homotopyCategoryMap (ofVertex₀ α) (homMk σ ≫ χ₁) ≫ homMk K =
      homotopyCategoryMap (ofVertex₀ α) (homMk σ ≫ χ₂) ≫ homMk K := by
    simpa only [homotopyCategoryMap_comp, Category.assoc] using heq
  exact congrArg (fun χ ↦ homotopyCategoryMap (ofVertex₀ α) χ ≫ homMk K)
    (hbij.1 ((hB u).1 hstep))

end ArrowsOverTriangle

end ArrowsOverTriangle

/-! ### Cones over a 2-simplex and composition of squares -/

section CompositionLaw

variable {C : SSet.{u}}

/-- The face restriction `Fun(Δ², C) ⟶ Fun(Δ¹, C)` along `stdSimplex.δ m : Δ¹ ⟶ Δ²`. -/
def triangleFace (C : SSet.{u}) (m : Fin 3) :
    (ihom (Δ[2] : SSet.{u})).obj C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (MonoidalClosed.pre (stdSimplex.δ m)).app C

theorem uncurry_comp_triangleFace {T : SSet.{u}} (q : T ⟶ (ihom (Δ[2] : SSet.{u})).obj C)
    (m : Fin 3) :
    uncurry (q ≫ triangleFace C m) = (stdSimplex.δ m ▷ T) ≫ uncurry q := by
  rw [triangleFace, uncurry_pre_app]

/-- The 2-simplex `α` as a vertex of `Fun(Δ², C)`. -/
def triangleVertexOfCompStruct {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (α : Edge.CompStruct f g h) : ((ihom (Δ[2] : SSet.{u})).obj C) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm α.simplex))

theorem uncurry_const_triangleVertexOfCompStruct {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) (T : SSet.{u}) :
    uncurry (SSet.const (triangleVertexOfCompStruct α) : T ⟶ (ihom (Δ[2] : SSet.{u})).obj C) =
      fst (Δ[2] : SSet.{u}) T ≫ SSet.yonedaEquiv.symm α.simplex := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T), ← SSet.yonedaEquiv_symm_zero,
    triangleVertexOfCompStruct, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry,
    whiskerLeft_fst_assoc]

private theorem triangleFace_app_triangleVertex {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) (m : Fin 3) {a b : C _⦋0⦌} (e : Edge a b)
    (hm : stdSimplex.δ m ≫ SSet.yonedaEquiv.symm α.simplex = SSet.yonedaEquiv.symm e.edge) :
    (triangleFace C m).app (op ⦋0⦌) (triangleVertexOfCompStruct α) = arrowVertexOfEdge e := by
  have heq : (SSet.const (triangleVertexOfCompStruct α) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      triangleFace C m = SSet.const (arrowVertexOfEdge e) := by
    apply uncurry_injective
    rw [uncurry_comp_triangleFace, uncurry_const_triangleVertexOfCompStruct,
      uncurry_const_arrowVertexOfEdge, whiskerRight_fst_assoc, hm]
  have h' := congrArg SSet.yonedaEquiv heq
  rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

theorem triangleFace_two_app_triangleVertex {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) :
    (triangleFace C 2).app (op ⦋0⦌) (triangleVertexOfCompStruct α) = arrowVertexOfEdge f :=
  triangleFace_app_triangleVertex α 2 f (ArrowsOverTriangle.δ₂_comp_simplex α)

theorem triangleFace_zero_app_triangleVertex {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) :
    (triangleFace C 0).app (op ⦋0⦌) (triangleVertexOfCompStruct α) = arrowVertexOfEdge g :=
  triangleFace_app_triangleVertex α 0 g (ArrowsOverTriangle.δ₀_comp_simplex α)

theorem triangleFace_one_app_triangleVertex {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) :
    (triangleFace C 1).app (op ⦋0⦌) (triangleVertexOfCompStruct α) = arrowVertexOfEdge h :=
  triangleFace_app_triangleVertex α 1 h (ArrowsOverTriangle.δ₁_comp_simplex α)

set_option backward.isDefEq.respectTransparency false in
private theorem mono_simplicialJoinInr_law (A B : SSet.{u}) :
    Mono (simplicialJoinInr A B) := by
  have hMonoInit : Mono (initial.to A) :=
    (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2 fun a _ _ ↦
      (((initialIsInitial (C := SSet.{u})).isInitialObj (SSet.evaluation.obj d)).to
        PEmpty.{u + 1} a).elim
  have h1 : Mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (initial.to A ×ₘ 𝟙 B)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono (initial.to A) (𝟙 B)
  have : IsIso (LeanFormalizations.Quasicategories.simplicialJoinInr (⊥_ SSet.{u}) B) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial B
  have hnat := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (initial.to A) (𝟙 B)
  rw [Category.id_comp] at hnat
  change Mono (LeanFormalizations.Quasicategories.simplicialJoinInr A B)
  rw [← hnat]
  exact mono_comp _ _

/-- **Cones over a 2-simplex from cones over its composable edges.** Given a 2-simplex `α`
witnessing `h ≃ g ∘ f` and cones `q_f`, `q_g` over `f`, `g` matching on the middle cone `c₁`,
there exists a cone `Q` over `α` in `Fun(Δ², C)` restricting to `q_f` on `δ 2` and `q_g` on `δ 0`.
Its restriction along `δ 1` is then a cone over `h` with endpoint evaluations `c₀` and `c₂`. -/
theorem exists_triangleCone_of_edgeCones [C.Quasicategory] {S : SSet.{u}}
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    {c₀ c₁ c₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {qf qg : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hqf : simplicialJoinInr _ _ ≫ qf = SSet.const (arrowVertexOfEdge f))
    (hqg : simplicialJoinInr _ _ ≫ qg = SSet.const (arrowVertexOfEdge g))
    (hf₀ : qf ≫ arrowEndpoint C 0 = c₀) (hf₁ : qf ≫ arrowEndpoint C 1 = c₁)
    (hg₀ : qg ≫ arrowEndpoint C 0 = c₁) (hg₁ : qg ≫ arrowEndpoint C 1 = c₂) :
    ∃ Q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[2] : SSet.{u})).obj C,
      simplicialJoinInr _ _ ≫ Q = SSet.const (triangleVertexOfCompStruct α) ∧
        Q ≫ triangleFace C 2 = qf ∧
        Q ≫ triangleFace C 0 = qg ∧
        (Q ≫ triangleFace C 1) ≫ arrowEndpoint C 0 = c₀ ∧
        (Q ≫ triangleFace C 1) ≫ arrowEndpoint C 1 = c₂ := by
  let K : SSet.{u} := simplicialJoin (Δ[0] : SSet.{u}) S
  let i : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
  let j : S ⟶ K := simplicialJoinInr (Δ[0] : SSet.{u}) S
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have : Mono j := mono_simplicialJoinInr_law (Δ[0] : SSet.{u}) S
  -- Build the horn map `Λ²₁ ⟶ Fun(K, C)` from `qf` (on face 2) and `qg` (on face 0).
  let uf : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C := curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry qf)
  let ug : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C := curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry qg)
  let F (m : Fin 3) (_ : m ≠ 1) : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
    if m = 0 then ug else uf
  have hF : horn.IsCompatible (i := (1 : Fin 3)) F := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b <;>
      try first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd hab (by decide)
    -- Only `(0, 2)`: `δ 1 ≫ ug = δ 0 ≫ uf`, both equal to `c₁`.
    change stdSimplex.δ (1 : Fin 2) ≫ ug = stdSimplex.δ (0 : Fin 2) ≫ uf
    apply uncurry_injective
    dsimp only [uf, ug]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
    have hL : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry qg =
        fst K (Δ[0] : SSet.{u}) ≫ c₁ := by
      have h' : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ (β_ K (Δ[1] : SSet.{u})).hom =
          fst K (Δ[0] : SSet.{u}) ≫ leftCylinderEndpoint 0 K := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [stdSimplex.δ_one_eq_const, leftCylinderEndpoint]
      rw [reassoc_of% h', ← curry_arrowEndpoint, curry_uncurry, hg₀]
    have hR : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫ uncurry qf =
        fst K (Δ[0] : SSet.{u}) ≫ c₁ := by
      have h' : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (β_ K (Δ[1] : SSet.{u})).hom =
          fst K (Δ[0] : SSet.{u}) ≫ leftCylinderEndpoint 1 K := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [stdSimplex.δ_zero_eq_const, leftCylinderEndpoint]
      rw [reassoc_of% h', ← curry_arrowEndpoint, curry_uncurry, hf₁]
    exact hL.trans hR.symm
  let map_horn : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⊗ K ⟶ C :=
    (β_ _ K).hom ≫ uncurry hF.desc
  let map_base : (Δ[2] : SSet.{u}) ⊗ S ⟶ C :=
    fst (Δ[2] : SSet.{u}) S ≫ SSet.yonedaEquiv.symm α.simplex
  have compat : (i ▷ S) ≫ map_base = ((Λ[2, (1 : Fin 3)] : SSet.{u}) ◁ j) ≫ map_horn := by
    -- Curry both sides to `Λ²₁ ⟶ Fun(S, C)` and apply `horn.hom_ext'`.
    have hcur : curry ((β_ S _).hom ≫ (i ▷ S) ≫ map_base) =
        curry ((β_ S _).hom ≫ ((Λ[2, (1 : Fin 3)] : SSet.{u}) ◁ j) ≫ map_horn) := by
      refine horn.hom_ext' fun m hm ↦ ?_
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
      have h1 : (S ◁ horn.ι (1 : Fin 3) m hm) ≫ (β_ S _).hom ≫ (i ▷ S) ≫ map_base =
          snd S (Δ[1] : SSet.{u}) ≫ stdSimplex.δ m ≫ SSet.yonedaEquiv.symm α.simplex := by
        dsimp only [map_base, i]
        have hstep : (S ◁ horn.ι (1 : Fin 3) m hm) ≫ (β_ S _).hom ≫
            ((horn 2 (1 : Fin 3)).ι ▷ S) ≫ fst (Δ[2] : SSet.{u}) S =
            snd S (Δ[1] : SSet.{u}) ≫ stdSimplex.δ m := by
          rw [whiskerRight_fst, braiding_hom_fst_assoc, whiskerLeft_snd_assoc, horn.ι_ι]
        exact (reassoc_of% hstep) (SSet.yonedaEquiv.symm α.simplex)
      have h2 : (S ◁ horn.ι (1 : Fin 3) m hm) ≫ (β_ S _).hom ≫
          ((Λ[2, (1 : Fin 3)] : SSet.{u}) ◁ j) ≫ map_horn =
          (j ▷ (Δ[1] : SSet.{u})) ≫ uncurry (F m hm) := by
        dsimp only [map_horn]
        have hbr : (S ◁ horn.ι (1 : Fin 3) m hm) ≫ (β_ S _).hom ≫
            ((Λ[2, (1 : Fin 3)] : SSet.{u}) ◁ j) ≫ (β_ _ K).hom =
            (j ▷ (Δ[1] : SSet.{u})) ≫ (K ◁ horn.ι (1 : Fin 3) m hm) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
          show (((S ◁ horn.ι (1 : Fin 3) m hm ≫ (β_ S _).hom) ≫
            (Λ[2, (1 : Fin 3)] : SSet.{u}) ◁ j) ≫ (β_ _ K).hom) =
            (j ▷ (Δ[1] : SSet.{u})) ≫ (K ◁ horn.ι (1 : Fin 3) m hm) by
              simpa only [Category.assoc] using hbr,
          Category.assoc, ← uncurry_natural_left, hF.ι_desc]
      rw [h1, h2]
      fin_cases m
      · -- `m = 0` (`g`)
        change snd S (Δ[1] : SSet.{u}) ≫ stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm α.simplex =
          (j ▷ (Δ[1] : SSet.{u})) ≫ uncurry ug
        dsimp only [ug]
        rw [ArrowsOverTriangle.δ₀_comp_simplex α, uncurry_curry]
        have h' : (j ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom =
            (β_ S (Δ[1] : SSet.{u})).hom ≫ ((Δ[1] : SSet.{u}) ◁ j) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [reassoc_of% h', ← uncurry_natural_left, hqg, uncurry_const_arrowVertexOfEdge,
          braiding_hom_fst_assoc]
      · exact absurd rfl hm
      · -- `m = 2` (`f`)
        change snd S (Δ[1] : SSet.{u}) ≫ stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm α.simplex =
          (j ▷ (Δ[1] : SSet.{u})) ≫ uncurry uf
        dsimp only [uf]
        rw [ArrowsOverTriangle.δ₂_comp_simplex α, uncurry_curry]
        have h' : (j ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom =
            (β_ S (Δ[1] : SSet.{u})).hom ≫ ((Δ[1] : SSet.{u}) ◁ j) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [reassoc_of% h', ← uncurry_natural_left, hqf, uncurry_const_arrowVertexOfEdge,
          braiding_hom_fst_assoc]
    have h' := congrArg (fun u ↦ (β_ _ S).hom ≫ uncurry u) hcur
    rw [uncurry_curry, uncurry_curry] at h'
    simpa only [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp] using h'
  -- Lift across the inner-anodyne pushout-product `pp.ι`.
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let b := pp.isPushout.desc map_base map_horn compat
  have hb : CommSq b pp.ι (terminal.from C) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have lifting := innerAnodyneExtensions_pushoutObjObjι' pp hi (terminal.from C)
    (mem_innerFibrations _)
  obtain ⟨fill⟩ := (lifting.sq_hasLift hb).exists_lift
  let H : (Δ[2] : SSet.{u}) ⊗ K ⟶ C := fill.l
  have hbase : ((Δ[2] : SSet.{u}) ◁ j) ≫ H = map_base := by
    change ((curriedTensor SSet.{u}).obj (Δ[2] : SSet.{u})).map j ≫ H = map_base
    rw [← pp.inl_ι, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have hhorn : (i ▷ K) ≫ H = map_horn := by
    change ((curriedTensor SSet.{u}).map i).app K ≫ H = map_horn
    rw [← pp.inr_ι, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]
  let Q : K ⟶ (ihom (Δ[2] : SSet.{u})).obj C := curry H
  have hQ_face (m : Fin 3) (hm : m ≠ 1) :
      (stdSimplex.δ m ▷ K) ≫ H = (β_ (Δ[1] : SSet.{u}) K).hom ≫ uncurry (F m hm) := by
    rw [← horn.ι_ι (1 : Fin 3) m hm, comp_whiskerRight, Category.assoc, hhorn]
    dsimp only [map_horn]
    have hbr : (horn.ι (1 : Fin 3) m hm ▷ K) ≫ (β_ _ K).hom =
        (β_ (Δ[1] : SSet.{u}) K).hom ≫ (K ◁ horn.ι (1 : Fin 3) m hm) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% hbr, ← uncurry_natural_left, hF.ι_desc]
  have hQ₂ : Q ≫ triangleFace C 2 = qf := by
    apply uncurry_injective
    rw [uncurry_comp_triangleFace, uncurry_curry, hQ_face 2 (by decide)]
    change (β_ (Δ[1] : SSet.{u}) K).hom ≫ uncurry uf = uncurry qf
    dsimp only [uf]
    rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  have hQ₀ : Q ≫ triangleFace C 0 = qg := by
    apply uncurry_injective
    rw [uncurry_comp_triangleFace, uncurry_curry, hQ_face 0 (by decide)]
    change (β_ (Δ[1] : SSet.{u}) K).hom ≫ uncurry ug = uncurry qg
    dsimp only [ug]
    rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  have hQ_base : simplicialJoinInr _ _ ≫ Q = SSet.const (triangleVertexOfCompStruct α) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_triangleVertexOfCompStruct]
    exact hbase
  refine ⟨Q, hQ_base, hQ₂, hQ₀, ?_, ?_⟩
  · -- `(Q ≫ triangleFace C 1) ≫ arrowEndpoint C 0 = c₀`
    have hδ : leftCylinderEndpoint 0 K ≫ (stdSimplex.δ (1 : Fin 3) ▷ K) =
        leftCylinderEndpoint 0 K ≫ (stdSimplex.δ (2 : Fin 3) ▷ K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, leftCylinderEndpoint, lift_fst_assoc,
          SSet.const_comp]
        congr 1
      · simp [leftCylinderEndpoint]
    rw [← hf₀, ← hQ₂, ← curry_uncurry (Q ≫ triangleFace C 1),
      ← curry_uncurry (Q ≫ triangleFace C 2), curry_arrowEndpoint, curry_arrowEndpoint,
      uncurry_comp_triangleFace, uncurry_comp_triangleFace, ← Category.assoc, ← Category.assoc, hδ]
  · -- `(Q ≫ triangleFace C 1) ≫ arrowEndpoint C 1 = c₂`
    have hδ : leftCylinderEndpoint 1 K ≫ (stdSimplex.δ (1 : Fin 3) ▷ K) =
        leftCylinderEndpoint 1 K ≫ (stdSimplex.δ (0 : Fin 3) ▷ K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, leftCylinderEndpoint, lift_fst_assoc,
          SSet.const_comp]
        congr 1
      · simp [leftCylinderEndpoint]
    rw [← hg₁, ← hQ₀, ← curry_uncurry (Q ≫ triangleFace C 1),
      ← curry_uncurry (Q ≫ triangleFace C 0), curry_arrowEndpoint, curry_arrowEndpoint,
      uncurry_comp_triangleFace, uncurry_comp_triangleFace, ← Category.assoc, ← Category.assoc, hδ]

/-- The slice of `Fun(Δ², C)` over `α`. -/
private abbrev TriangleSlice {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (α : Edge.CompStruct f g h) : SSet.{u} :=
  simplicialOvercategory (SSet.const (triangleVertexOfCompStruct α) :
    (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[2] : SSet.{u})).obj C)

private def triangleSliceSimplicesMap {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) :
    (Δ[1] : SSet.{u}) ⊗ (TriangleSlice α ⊗ Δ[2]) ⟶ C :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫
    uncurry (uncurry (overcategoryArrow (SSet.const (triangleVertexOfCompStruct α))))

private theorem curry_triangleSliceSimplicesMap_arrowEndpoint_one {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h) :
    curry (triangleSliceSimplicesMap α) ≫ arrowEndpoint C 1 =
      snd (TriangleSlice α) (Δ[2] : SSet.{u}) ≫ SSet.yonedaEquiv.symm α.simplex := by
  have h1 : leftCylinderEndpoint 1 (TriangleSlice α ⊗ Δ[2]) ≫
      lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        (β_ (TriangleSlice α) (Δ[2] : SSet.{u})).hom ≫
          ((Δ[2] : SSet.{u}) ◁ leftCylinderEndpoint 1 (TriangleSlice α)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [curry_arrowEndpoint, triangleSliceSimplicesMap, reassoc_of% h1, ← uncurry_natural_left,
    ← curry_arrowEndpoint, curry_uncurry, overcategoryArrow_arrowEndpoint_one_law,
    uncurry_const_triangleVertexOfCompStruct, braiding_hom_fst_assoc]

/-- Every object of `Fun(Δ², C)_{/α}` gives a 2-simplex of `ArrowsOverTriangle α`. -/
private def triangleSliceSimplices {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (α : Edge.CompStruct f g h) :
    TriangleSlice α ⊗ Δ[2] ⟶ ArrowsOverTriangle α :=
  pullback.lift (curry (triangleSliceSimplicesMap α)) (snd _ _)
    (curry_triangleSliceSimplicesMap_arrowEndpoint_one α)

private theorem triangleSliceSimplices_face {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h) (m : Fin 3) {a b : C _⦋0⦌} (e : Edge a b)
    (hm : stdSimplex.δ m ≫ SSet.yonedaEquiv.symm α.simplex = SSet.yonedaEquiv.symm e.edge)
    (ι : ArrowsOver e ⟶ ArrowsOverTriangle α)
    (hι₁ : ι ≫ ArrowsOverTriangle.toArrow α = ArrowsOver.toArrow e)
    (hι₂ : ι ≫ ArrowsOverTriangle.toTriangle α = ArrowsOver.toInterval e ≫ stdSimplex.δ m) :
    ((TriangleSlice α) ◁ stdSimplex.δ m) ≫ triangleSliceSimplices α =
      (sliceMapOfEq (triangleFace C m) (triangleVertexOfCompStruct α)
        (triangleFace_app_triangleVertex α m e hm) ▷ Δ[1]) ≫ arrowSliceSquares e ≫ ι := by
  apply pullback.hom_ext
  · rw [Category.assoc, triangleSliceSimplices, pullback.lift_fst, Category.assoc, Category.assoc,
      hι₁, arrowSliceSquares, pullback.lift_fst, ← curry_natural_left, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_curry, triangleSliceSimplicesMap, arrowSliceSquaresMap]
    have hL : ((Δ[1] : SSet.{u}) ◁ (TriangleSlice α ◁ stdSimplex.δ m)) ≫
        lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫
          (stdSimplex.δ m ▷ ((Δ[1] : SSet.{u}) ⊗ TriangleSlice α)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    have hR : ((Δ[1] : SSet.{u}) ◁
        (sliceMapOfEq (triangleFace C m) _ (triangleFace_app_triangleVertex α m e hm) ▷ Δ[1])) ≫
        lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
        lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫
          ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁
            sliceMapOfEq (triangleFace C m) _ (triangleFace_app_triangleVertex α m e hm))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [reassoc_of% hL, reassoc_of% hR]
    congr 1
    rw [← uncurry_natural_left, ← uncurry_natural_left,
      ← overcategoryArrow_comp_ihom_map (triangleFace C m) _
        (triangleFace_app_triangleVertex α m e hm),
      uncurry_natural_right, uncurry_comp_triangleFace]
  · rw [Category.assoc, triangleSliceSimplices, pullback.lift_snd, Category.assoc, Category.assoc,
      hι₂, arrowSliceSquares, pullback.lift_snd_assoc, whiskerLeft_snd, whiskerRight_snd_assoc]

/-- **Composition law for `arrowConeSquareClass`.** For a 2-simplex `α : Edge.CompStruct f g h`
witnessing `h ≃ g ∘ f` and limit cones `c₀, c₁, c₂` for `x ^ S`, `y ^ S`, `z ^ S`, the composite
of the squares for `f` and `g` in `HomotopyCategory (ArrowsOverTriangle α)` equals the square
for `h`. -/
theorem arrowConeSquareClass_comp [C.Quasicategory] {S : SSet.{u}}
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    {c₀ c₁ c₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hc₂ : simplicialJoinInr _ _ ≫ c₂ = SSet.const z)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (hlim₂ : IsLimitDiagram c₂)
    (k : S _⦋0⦌) :
    ArrowsOverTriangle.map₀₁ α (arrowConeSquareClass f hc₀ hc₁ hlim₁ k) ≫
        ArrowsOverTriangle.map₁₂ α (arrowConeSquareClass g hc₁ hc₂ hlim₂ k) =
      ArrowsOverTriangle.map₀₂ α (arrowConeSquareClass h hc₀ hc₂ hlim₂ k) := by
  obtain ⟨qf, hqf, hf₀, hf₁⟩ := exists_arrowCone f c₀ c₁ hc₀ hc₁ hlim₁
  obtain ⟨qg, hqg, hg₀, hg₁⟩ := exists_arrowCone g c₁ c₂ hc₁ hc₂ hlim₂
  obtain ⟨Q, hQ, hQ₂, hQ₀, hQ₁₀, hQ₁₁⟩ :=
    exists_triangleCone_of_edgeCones α hqf hqg hf₀ hf₁ hg₀ hg₁
  let qh := Q ≫ triangleFace C 1
  have hqh : simplicialJoinInr _ _ ≫ qh = SSet.const (arrowVertexOfEdge h) := by
    rw [← Category.assoc, hQ, SSet.const_comp, triangleFace_one_app_triangleVertex α]
  rw [arrowConeSquareClass_eq f hc₀ hc₁ hlim₀ hlim₁ k hqf hf₀ hf₁,
    arrowConeSquareClass_eq g hc₁ hc₂ hlim₁ hlim₂ k hqg hg₀ hg₁,
    arrowConeSquareClass_eq h hc₀ hc₂ hlim₀ hlim₂ k hqh hQ₁₀ hQ₁₁]
  -- Evaluate `Q` at `k` to obtain a 2-simplex `σ` in `ArrowsOverTriangle α`.
  let vQ : (TriangleSlice α) _⦋0⦌ := cotensorEvaluation Q hQ k
  let σ : (Δ[2] : SSet.{u}) ⟶ ArrowsOverTriangle α :=
    lift (SSet.const vQ) (𝟙 (Δ[2] : SSet.{u})) ≫ triangleSliceSimplices α
  -- Identify the three faces of `σ` with the three `arrowConeSquare` edges.
  let ef : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (cotensorEvaluation c₀ hc₀ k))
      ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ k)) :=
    ((arrowConeSquare f hqf hc₀ hc₁ hf₀ hf₁ k).map (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
  let eg : Edge ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) (cotensorEvaluation c₁ hc₁ k))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) (cotensorEvaluation c₂ hc₂ k)) :=
    ((arrowConeSquare g hqg hc₁ hc₂ hg₀ hg₁ k).map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (cotensorEvaluation c₀ hc₀ k))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) (cotensorEvaluation c₂ hc₂ k)) :=
    ((arrowConeSquare h hqh hc₀ hc₂ hQ₁₀ hQ₁₁ k).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have hface (m : Fin 3) {a b : C _⦋0⦌} (e : Edge a b)
      (hm : stdSimplex.δ m ≫ SSet.yonedaEquiv.symm α.simplex = SSet.yonedaEquiv.symm e.edge)
      (ι : ArrowsOver e ⟶ ArrowsOverTriangle α)
      (hι₁ : ι ≫ ArrowsOverTriangle.toArrow α = ArrowsOver.toArrow e)
      (hι₂ : ι ≫ ArrowsOverTriangle.toTriangle α = ArrowsOver.toInterval e ≫ stdSimplex.δ m)
      (qe : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (hqe : simplicialJoinInr _ _ ≫ qe = SSet.const (arrowVertexOfEdge e))
      (hQm : Q ≫ triangleFace C m = qe) :
      stdSimplex.δ m ≫ σ =
        SSet.yonedaEquiv.symm ((arrowSliceSquare e (cotensorEvaluation qe hqe k)).map ι).edge := by
    have hδ : stdSimplex.δ m ≫ lift (SSet.const vQ) (𝟙 (Δ[2] : SSet.{u})) =
        lift (SSet.const vQ) (𝟙 (Δ[1] : SSet.{u})) ≫ ((TriangleSlice α) ◁ stdSimplex.δ m) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hδ, Category.assoc,
      triangleSliceSimplices_face α m e hm ι hι₁ hι₂, ← Category.assoc]
    have hpt : lift (SSet.const vQ) (𝟙 (Δ[1] : SSet.{u})) ≫
        (sliceMapOfEq (triangleFace C m) (triangleVertexOfCompStruct α)
          (triangleFace_app_triangleVertex α m e hm) ▷ Δ[1]) =
        lift (SSet.const (cotensorEvaluation qe hqe k)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
        congr 1
        dsimp only [vQ]
        subst hQm
        exact sliceMapOfEq_cotensorEvaluation (triangleFace C m)
          (triangleFace_app_triangleVertex α m e hm) Q hQ hqe k
      · simp
    rw [hpt, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_arrowSliceSquare,
      Category.assoc]
  have hcomp : Edge.CompStruct ef eg eh :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp,
          hface 2 f (ArrowsOverTriangle.δ₂_comp_simplex α) (ArrowsOverTriangle.ofEdge₀₁ α)
            (ArrowsOverTriangle.ofEdge₀₁_toArrow α) (ArrowsOverTriangle.ofEdge₀₁_toTriangle α)
            qf hqf hQ₂, Equiv.apply_symm_apply]
        dsimp only [ef]
        change ((arrowSliceSquare f (cotensorEvaluation qf hqf k)).map _).edge =
          ((arrowConeSquare f hqf hc₀ hc₁ hf₀ hf₁ k).map _).edge
        rw [Edge.map_edge, Edge.map_edge, arrowConeSquare_edge])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp,
          hface 0 g (ArrowsOverTriangle.δ₀_comp_simplex α) (ArrowsOverTriangle.ofEdge₁₂ α)
            (ArrowsOverTriangle.ofEdge₁₂_toArrow α) (ArrowsOverTriangle.ofEdge₁₂_toTriangle α)
            qg hqg hQ₀, Equiv.apply_symm_apply]
        dsimp only [eg]
        change ((arrowSliceSquare g (cotensorEvaluation qg hqg k)).map _).edge =
          ((arrowConeSquare g hqg hc₁ hc₂ hg₀ hg₁ k).map _).edge
        rw [Edge.map_edge, Edge.map_edge, arrowConeSquare_edge])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp,
          hface 1 h (ArrowsOverTriangle.δ₁_comp_simplex α) (ArrowsOverTriangle.ofEdge₀₂ α)
            (ArrowsOverTriangle.ofEdge₀₂_toArrow α) (ArrowsOverTriangle.ofEdge₀₂_toTriangle α)
            qh hqh rfl, Equiv.apply_symm_apply]
        dsimp only [eh]
        change ((arrowSliceSquare h (cotensorEvaluation qh hqh k)).map _).edge =
          ((arrowConeSquare h hqh hc₀ hc₂ hQ₁₀ hQ₁₁ k).map _).edge
        rw [Edge.map_edge, Edge.map_edge, arrowConeSquare_edge])
  have hmk := HomotopyCategory.homMk_comp_homMk hcomp
  have hef : homMk ef = ArrowsOverTriangle.map₀₁ α (homMk (arrowConeSquare f hqf hc₀ hc₁ hf₀ hf₁ k)) := by
    dsimp only [ef, ArrowsOverTriangle.map₀₁]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  have heg : homMk eg = ArrowsOverTriangle.map₁₂ α (homMk (arrowConeSquare g hqg hc₁ hc₂ hg₀ hg₁ k)) := by
    dsimp only [eg, ArrowsOverTriangle.map₁₂]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  have heh : homMk eh = ArrowsOverTriangle.map₀₂ α (homMk (arrowConeSquare h hqh hc₀ hc₂ hQ₁₀ hQ₁₁ k)) := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  rwa [hef, heg, heh] at hmk

/-- **Composition law for `cotensorComponentsMap`.** For a 2-simplex `α : Edge.CompStruct f g h`
witnessing `h ≃ g ∘ f`, the composite of the induced maps for `f` and `g` in
`HomotopyCategory (ArrowsOverTriangle α)` equals the induced map for `h`. -/
theorem cotensorComponentsMap_comp_law [C.Quasicategory] {S : SSet.{u}}
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c₀ c₁ c₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hc₂ : simplicialJoinInr _ _ ≫ c₂ = SSet.const z)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (hlim₂ : IsLimitDiagram c₂)
    (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₂ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁)
    (σ₂ : Edge (cotensorEvaluation c₂ hc₂ k) t₂) (ht₂ : IsTruncatedObject 0 t₂) :
    ArrowsOverTriangle.map₀₁ α (cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) ≫
        ArrowsOverTriangle.map₁₂ α (cotensorComponentsMap g hC hc₁ hc₂ hlim₂ k hσ₁ σ₂ ht₂) =
      ArrowsOverTriangle.map₀₂ α (cotensorComponentsMap h hC hc₀ hc₂ hlim₂ k hσ₀ σ₂ ht₂) := by
  refine ArrowsOverTriangle.eq_of_comp_ofVertex₀ α hC hσ₀ ht₂ ?_
  rw [← Category.assoc, ← ArrowsOverTriangle.map₀₁_comp_ofSource,
    cotensorComponentsMap_comp, ArrowsOverTriangle.map₀₁_comp_ofTarget, Category.assoc,
    ← ArrowsOverTriangle.map₁₂_comp_ofSource, cotensorComponentsMap_comp,
    ArrowsOverTriangle.map₁₂_comp_ofTarget, ← Category.assoc,
    arrowConeSquareClass_comp α hc₀ hc₁ hc₂ hlim₀ hlim₁ hlim₂ k,
    ← ArrowsOverTriangle.map₀₂_comp_ofTarget, ← cotensorComponentsMap_comp,
    ArrowsOverTriangle.map₀₂_comp_ofSource]

/-- **Composition law in `Fun(Δ¹, C)`.** For `α : Edge.CompStruct f g h`, the underlying arrow maps
of `cotensorComponentsMap` compose strictly in `HomotopyCategory (Fun(Δ¹, C))`. -/
theorem ArrowsOver.arrowMap_cotensorComponentsMap_comp [C.Quasicategory] {S : SSet.{u}}
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c₀ c₁ c₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hc₂ : simplicialJoinInr _ _ ≫ c₂ = SSet.const z)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (hlim₂ : IsLimitDiagram c₂)
    (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₂ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁)
    (σ₂ : Edge (cotensorEvaluation c₂ hc₂ k) t₂) (ht₂ : IsTruncatedObject 0 t₂) :
    ArrowsOver.arrowMap f (cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) ≫
        ArrowsOver.arrowMap g (cotensorComponentsMap g hC hc₁ hc₂ hlim₂ k hσ₁ σ₂ ht₂) =
      ArrowsOver.arrowMap h (cotensorComponentsMap h hC hc₀ hc₂ hlim₂ k hσ₀ σ₂ ht₂) := by
  have hlaw := congrArg (homotopyCategoryMap (ArrowsOverTriangle.toArrow α))
    (cotensorComponentsMap_comp_law α hC hc₀ hc₁ hc₂ hlim₀ hlim₁ hlim₂ k hσ₀ hσ₁ ht₁ σ₂ ht₂)
  rw [homotopyCategoryMap_comp] at hlaw
  rw [← ArrowsOverTriangle.toArrow_map₀₁ α, ← ArrowsOverTriangle.toArrow_map₁₂ α,
    ← ArrowsOverTriangle.toArrow_map₀₂ α]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.toArrow α) _), hlaw]

end CompositionLaw

/-! ### Pullback-factored induced maps in the slice -/

section PullbackMaps

variable {C : SSet.{u}} [C.Quasicategory]

/-- Given a `SlicePullback P` along `f : x ⟶ y`, every morphism `u ⟶ v` over `f` factors through
the Cartesian projection `P.overEdge v : f^* v ⟶ v` by a unique morphism `u ⟶ f^* v` in
`HomotopyCategory (C_{/x})`. -/
theorem SlicePullback.existsUnique_factorOverEdge {x y : C _⦋0⦌} {f : Edge x y}
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    ∃! χ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v),
      homotopyCategoryMap (ArrowsOver.ofSource f) χ ≫ homMk (P.overEdge v) = ψ :=
  ((ArrowsOver.bijective_comp (P.overEdge v) (P.isCartesianEdge_overEdge v)
    (ArrowsOver.ofSource_app_toInterval f _ _)).comp
    (ArrowsOver.bijective_map_ofSource u _)).existsUnique ψ

/-- The unique factorization `u ⟶ f^* v` in `HomotopyCategory (C_{/x})` of a morphism `u ⟶ v`
over `f`. -/
def SlicePullback.factorOverEdge {x y : C _⦋0⦌} {f : Edge x y}
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    HomotopyCategory.mk u ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v) :=
  (P.existsUnique_factorOverEdge ψ).choose

theorem SlicePullback.factorOverEdge_spec {x y : C _⦋0⦌} {f : Edge x y}
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v)) :
    homotopyCategoryMap (ArrowsOver.ofSource f) (P.factorOverEdge ψ) ≫ homMk (P.overEdge v) = ψ :=
  (P.existsUnique_factorOverEdge ψ).choose_spec.1

theorem SlicePullback.eq_factorOverEdge {x y : C _⦋0⦌} {f : Edge x y}
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget f).app (op ⦋0⦌) v))
    {χ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v)}
    (hχ : homotopyCategoryMap (ArrowsOver.ofSource f) χ ≫ homMk (P.overEdge v) = ψ) :
    χ = P.factorOverEdge ψ :=
  (P.existsUnique_factorOverEdge ψ).choose_spec.2 χ hχ

/-- **The pullback-factored induced map `t ⟶ f^* t'` in `HomotopyCategory (C_{/x})`.** For
`S = Sⁿ` and `0`-truncations `σ`, `σ'`, this is the morphism `πₙ(x) ⟶ f^* πₙ(y)` in the homotopy
category of `C_{/x}` of HTT Lemma 6.5.1.9. -/
def cotensorComponentsPullbackMap {S : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t') :
    HomotopyCategory.mk t ⟶ HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t') :=
  P.factorOverEdge (cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ σ' ht')

theorem cotensorComponentsPullbackMap_spec {S : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t') :
    homotopyCategoryMap (ArrowsOver.ofSource f)
        (cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ σ' ht') ≫
      homMk (P.overEdge t') =
      cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ σ' ht' :=
  P.factorOverEdge_spec _

/-- Canonical isomorphism `P.functor t ≅ t` in `HomotopyCategory (C_{/x})` for any pullback functor
`P` along `Edge.id x`. -/
def SlicePullback.idIso {x : C _⦋0⦌}
    (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge))
    (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t) ≅ HomotopyCategory.mk t := by
  have hB₁ (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk t ↦
        homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) χ ≫ homMk (idArrowOverId x t) :=
    (ArrowsOver.bijective_comp (idArrowOverId x t) (isCartesianEdge_idArrowOverId x t)
      (ArrowsOver.ofSource_app_toInterval (Edge.id x) _ _)).comp
      (ArrowsOver.bijective_map_ofSource u t)
  have hB₂ (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk u ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t) ↦
          homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) χ ≫ homMk (P.overEdge t) :=
    (ArrowsOver.bijective_comp (P.overEdge t) (P.isCartesianEdge_overEdge t)
      (ArrowsOver.ofSource_app_toInterval (Edge.id x) _ _)).comp
      (ArrowsOver.bijective_map_ofSource u _)
  let hom := (hB₁ (P.functor.app (op ⦋0⦌) t)).2 (homMk (P.overEdge t))
  let inv := (hB₂ t).2 (homMk (idArrowOverId x t))
  have hhom : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) hom.choose ≫
      homMk (idArrowOverId x t) = homMk (P.overEdge t) := hom.choose_spec
  have hinv : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) inv.choose ≫
      homMk (P.overEdge t) = homMk (idArrowOverId x t) := inv.choose_spec
  exact
    { hom := hom.choose
      inv := inv.choose
      hom_inv_id := (hB₂ _).1 (by
        dsimp only
        rw [homotopyCategoryMap_comp, Category.assoc, hinv, hhom, homotopyCategoryMap_id_law,
          Category.id_comp])
      inv_hom_id := (hB₁ _).1 (by
        dsimp only
        rw [homotopyCategoryMap_comp, Category.assoc, hhom, hinv, homotopyCategoryMap_id_law,
          Category.id_comp]) }

theorem SlicePullback.idIso_inv_comp_overEdge {x : C _⦋0⦌}
    (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge))
    (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) (P.idIso t).inv ≫
      homMk (P.overEdge t) = homMk (idArrowOverId x t) :=
  ((ArrowsOver.bijective_comp (P.overEdge t) (P.isCartesianEdge_overEdge t)
    (ArrowsOver.ofSource_app_toInterval (Edge.id x) _ _)).comp
    (ArrowsOver.bijective_map_ofSource t _)).2 (homMk (idArrowOverId x t)) |>.choose_spec

/-- **Slice identity law for `cotensorComponentsPullbackMap`.** For any pullback functor `P` along
`Edge.id x`, `cotensorComponentsPullbackMap (Edge.id x)` composed with the canonical isomorphism
`P.idIso t : P.functor t ≅ t` is the identity morphism in `HomotopyCategory (C_{/x})`. -/
theorem cotensorComponentsPullbackMap_id {S : SSet.{u}} {x : C _⦋0⦌}
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge))
    {c : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc : simplicialJoinInr _ _ ≫ c = SSet.const x) (hlim : IsLimitDiagram c) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c hc k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (ht : IsTruncatedObject 0 t) :
    cotensorComponentsPullbackMap (Edge.id x) hC P hc hc hlim k hσ σ ht ≫ (P.idIso t).hom =
      𝟙 (HomotopyCategory.mk t) := by
  have heq : cotensorComponentsPullbackMap (Edge.id x) hC P hc hc hlim k hσ σ ht =
      (P.idIso t).inv := by
    symm
    refine P.eq_factorOverEdge _ ?_
    rw [P.idIso_inv_comp_overEdge, cotensorComponentsMap_id hC hc hlim k hσ ht]
  rw [heq, Iso.inv_hom_id]

/-- Canonical pullback composition isomorphism `f^* (g^* v) ≅ h^* v` in `HomotopyCategory (C_{/x})`
for a 2-simplex `α : Edge.CompStruct f g h`. -/
def SlicePullback.compIso {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (α : Edge.CompStruct f g h)
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    HomotopyCategory.mk (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)) ≅
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) v) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle α) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 this))
  let ef : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌)
        (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)))
      ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)) :=
    ((Pf.overEdge (Pg.functor.app (op ⦋0⦌) v)).map (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
  let eg : Edge ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v) :=
    ((Pg.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (Ph.functor.app (op ⦋0⦌) v))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v) :=
    ((Ph.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have hef_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm ef.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change SSet.yonedaEquiv.symm ((Pf.overEdge _).map (ArrowsOverTriangle.ofEdge₀₁ α)).edge ≫
        ArrowsOverTriangle.toArrow α |> IsCartesianEdge (arrowEndpoint C 1)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₁_toArrow, Pf.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Pf.isCartesianEdge_square _
  have heg_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm eg.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change SSet.yonedaEquiv.symm ((Pg.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α |> IsCartesianEdge (arrowEndpoint C 1)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₁₂_toArrow, Pg.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Pg.isCartesianEdge_square v
  have heh_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm eh.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change SSet.yonedaEquiv.symm ((Ph.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α |> IsCartesianEdge (arrowEndpoint C 1)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Ph.isCartesianEdge_square v
  let hcomp_ex := exists_homMk_eq (homMk ef ≫ homMk eg)
  let efg := hcomp_ex.choose
  have hefg_eq : homMk efg = homMk ef ≫ homMk eg := hcomp_ex.choose_spec
  let s_ex := compStruct_of_homMk_comp_eq hefg_eq.symm
  let s := s_ex.some
  have hefg_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm efg.edge) := by
    rw [isCartesianEdge_iff_shared] at hef_cart heg_cart ⊢
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm s.simplex =
        SSet.yonedaEquiv.symm eg.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm s.simplex =
        SSet.yonedaEquiv.symm ef.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm s.simplex =
        SSet.yonedaEquiv.symm efg.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
    rw [← h1]
    exact (LeanFormalizations.Quasicategories.isCartesianEdge_first_iff_long_of_isCartesianEdge_last
      (ArrowsOverTriangle.toTriangle α) (SSet.yonedaEquiv.symm s.simplex)
      (h0.symm ▸ heg_cart)).1 (h2.symm ▸ hef_cart)
  have hB₁ (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk u ⟶
        HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) v) ↦
          homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) χ ≫ homMk eh :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) eh
      heh_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α u _)
  have hB₂ (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      Function.Bijective fun χ : HomotopyCategory.mk u ⟶
        HomotopyCategory.mk (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)) ↦
          homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) χ ≫ homMk efg :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) efg
      hefg_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α u _)
  let hom := (hB₁ _).2 (homMk efg)
  let inv := (hB₂ _).2 (homMk eh)
  have hhom : homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) hom.choose ≫ homMk eh =
      homMk efg := hom.choose_spec
  have hinv : homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) inv.choose ≫ homMk efg =
      homMk eh := inv.choose_spec
  exact
    { hom := hom.choose
      inv := inv.choose
      hom_inv_id := (hB₂ _).1 (by
        dsimp only
        rw [homotopyCategoryMap_comp, Category.assoc, hinv, hhom, homotopyCategoryMap_id_law,
          Category.id_comp])
      inv_hom_id := (hB₁ _).1 (by
        dsimp only
        rw [homotopyCategoryMap_comp, Category.assoc, hhom, hinv, homotopyCategoryMap_id_law,
          Category.id_comp]) }

theorem SlicePullback.compIso_hom_spec {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (α : Edge.CompStruct f g h)
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) (SlicePullback.compIso α Pf Pg Ph v).hom ≫
        ArrowsOverTriangle.map₀₂ α (homMk (Ph.overEdge v)) =
      ArrowsOverTriangle.map₀₁ α (homMk (Pf.overEdge (Pg.functor.app (op ⦋0⦌) v))) ≫
        ArrowsOverTriangle.map₁₂ α (homMk (Pg.overEdge v)) := by
  dsimp only [SlicePullback.compIso]
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (Ph.functor.app (op ⦋0⦌) v))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v) :=
    ((Ph.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have hspec :=
    ((bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) eh
      (by
        refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
        change IsCartesianEdge (arrowEndpoint C 1)
          (SSet.yonedaEquiv.symm ((Ph.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
            ArrowsOverTriangle.toArrow α)
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
          ArrowsOverTriangle.ofEdge₀₂_toArrow, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
          SlicePullback.overMap, pullback.lift_fst]
        exact Ph.isCartesianEdge_square v)
      (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α
        (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v))
        (Ph.functor.app (op ⦋0⦌) v))).2
      (homMk (exists_homMk_eq (homMk (((Pf.overEdge (Pg.functor.app (op ⦋0⦌) v)).map
          (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)) ≫
        homMk (((Pg.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)))).choose)
      |>.choose_spec
  have heh : ArrowsOverTriangle.map₀₂ α (homMk (Ph.overEdge v)) = homMk eh := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  have hef : ArrowsOverTriangle.map₀₁ α (homMk (Pf.overEdge (Pg.functor.app (op ⦋0⦌) v))) =
      homMk (((Pf.overEdge (Pg.functor.app (op ⦋0⦌) v)).map (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)) := by
    dsimp only [ArrowsOverTriangle.map₀₁]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  have heg : ArrowsOverTriangle.map₁₂ α (homMk (Pg.overEdge v)) =
      homMk (((Pg.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)) := by
    dsimp only [ArrowsOverTriangle.map₁₂]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  rw [heh, hef, heg]
  exact hspec.trans (exists_homMk_eq _).choose_spec

/-- **Slice composition law for `cotensorComponentsPullbackMap`.** For `α : Edge.CompStruct f g h`
and pullback functors `Pf`, `Pg`, `Ph`, the induced maps `t₀ ⟶ f^* t₁`, `t₁ ⟶ g^* t₂`, and
`t₀ ⟶ h^* t₂` compose compatibly with the canonical pullback composition isomorphism
`f^* (g^* t₂) ≅ h^* t₂` in `HomotopyCategory (C_{/x})`. -/
theorem cotensorComponentsPullbackMap_comp {S : SSet.{u}}
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
    {c₀ c₁ c₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hc₂ : simplicialJoinInr _ _ ≫ c₂ = SSet.const z)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (hlim₂ : IsLimitDiagram c₂)
    (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₂ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁)
    (σ₂ : Edge (cotensorEvaluation c₂ hc₂ k) t₂) (ht₂ : IsTruncatedObject 0 t₂) :
    cotensorComponentsPullbackMap f hC Pf hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁ ≫
        homotopyCategoryMap Pf.functor
          (cotensorComponentsPullbackMap g hC Pg hc₁ hc₂ hlim₂ k hσ₁ σ₂ ht₂) ≫
        (SlicePullback.compIso α Pf Pg Ph t₂).hom =
      cotensorComponentsPullbackMap h hC Ph hc₀ hc₂ hlim₂ k hσ₀ σ₂ ht₂ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (Ph.functor.app (op ⦋0⦌) t₂))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) t₂) :=
    ((Ph.overEdge t₂).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have heh_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm eh.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change SSet.yonedaEquiv.symm ((Ph.overEdge t₂).map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α |> IsCartesianEdge (arrowEndpoint C 1)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Ph.isCartesianEdge_square t₂
  have hB : Function.Bijective fun χ : HomotopyCategory.mk t₀ ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) t₂) ↦
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) χ ≫ homMk eh :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) eh
      heh_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α t₀ _)
  have heh_eq : homMk eh = ArrowsOverTriangle.map₀₂ α (homMk (Ph.overEdge t₂)) := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  refine hB.1 ?_
  dsimp only
  rw [heh_eq, homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    SlicePullback.compIso_hom_spec α Pf Pg Ph t₂]
  -- Apply naturality of `Pf.overEdge` to `cotensorComponentsPullbackMap g`.
  have hnat : homotopyCategoryMap (ArrowsOver.ofSource f)
        (homotopyCategoryMap Pf.functor
          (cotensorComponentsPullbackMap g hC Pg hc₁ hc₂ hlim₂ k hσ₁ σ₂ ht₂)) ≫
      homMk (Pf.overEdge (Pg.functor.app (op ⦋0⦌) t₂)) =
      homMk (Pf.overEdge t₁) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget f)
          (cotensorComponentsPullbackMap g hC Pg hc₁ hc₂ hlim₂ k hσ₁ σ₂ ht₂) := by
    obtain ⟨eg, heg⟩ := exists_homMk_eq
      (cotensorComponentsPullbackMap g hC Pg hc₁ hc₂ hlim₂ k hσ₁ σ₂ ht₂)
    rw [← heg, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (Pf.homMk_overEdge_naturality eg).symm
  rw [← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α)
      (homotopyCategoryMap Pf.functor _)),
    ← ArrowsOverTriangle.map₀₁_comp_ofSource, hnat, ArrowsOverTriangle.map₀₁_comp_ofTarget,
    ← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) _),
    ← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) _),
    ← ArrowsOverTriangle.map₀₁_comp_ofSource, cotensorComponentsPullbackMap_spec,
    Category.assoc, ← ArrowsOverTriangle.map₁₂_comp_ofSource, cotensorComponentsPullbackMap_spec,
    cotensorComponentsMap_comp_law α hC hc₀ hc₁ hc₂ hlim₀ hlim₁ hlim₂ k hσ₀ hσ₁ ht₁ σ₂ ht₂,
    ← ArrowsOverTriangle.map₀₂_comp_ofSource, cotensorComponentsPullbackMap_spec]

/-- Basepoint preservation for the pullback-factored induced map `t ⟶ f^* t'`. -/
theorem cotensorComponentsPullbackMap_basePoint {S : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ : Edge (cotensorEvaluation c₀ hc₀ k) t}
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t') (ht' : IsTruncatedObject 0 t')
    {κ₀ κ₁ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h'₀ : IsConstantConeMorphism x c₀ κ₀) (h'₁ : IsConstantConeMorphism y c₁ κ₁)
    {b : Edge (overcategoryVertex (Edge.id x)) t}
    {b' : Edge (overcategoryVertex (Edge.id y)) t'}
    (hb : homMk (h'₀.constantPoint k) ≫ homMk σ = homMk b)
    (hb' : homMk (h'₁.constantPoint k) ≫ homMk σ' = homMk b') :
    homMk b ≫ cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ σ' ht' =
      P.factorOverEdge (homMk (identityArrowSquare f)) ≫ homotopyCategoryMap P.functor (homMk b') := by
  refine (P.existsUnique_factorOverEdge
    (homMk (identityArrowSquare f) ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk b'))).unique ?_ ?_
  · rw [homotopyCategoryMap_comp, Category.assoc, cotensorComponentsPullbackMap_spec]
    exact cotensorComponentsMap_basePoint f hC hc₀ hc₁ hlim₀ hlim₁ k hσ σ' ht' h'₀ h'₁ hb hb'
  · rw [homotopyCategoryMap_comp, Category.assoc, homotopyCategoryMap_homMk,
      homotopyCategoryMap_homMk, ← P.homMk_overEdge_naturality b', ← Category.assoc,
      P.factorOverEdge_spec, homotopyCategoryMap_homMk]

end PullbackMaps

/-! ### Equivalence preservation -/

section EquivalencePreservation

variable {C : SSet.{u}} [C.Quasicategory]

/-- **Equivalence preservation in `Fun(Δ¹, C)`.** If `f : x ⟶ y` is an equivalence in `C`, then the
induced arrow map `ArrowsOver.arrowMap f (cotensorComponentsMap f ...)` is an isomorphism in
`HomotopyCategory (Fun(Δ¹, C))`. -/
theorem isIso_arrowMap_cotensorComponentsMap {S : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (hf : IsIso (homMk f)) (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    (ht₀ : IsTruncatedObject 0 t₀)
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁) :
    IsIso (ArrowsOver.arrowMap f (cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁)) := by
  obtain ⟨g, hg⟩ := exists_homMk_eq (inv (homMk f))
  have hfg : homMk f ≫ homMk g = homMk (Edge.id x) := by
    rw [hg, IsIso.hom_inv_id, HomotopyCategory.homMk_id]
  have hgf : homMk g ≫ homMk f = homMk (Edge.id y) := by
    rw [hg, IsIso.inv_hom_id, HomotopyCategory.homMk_id]
  obtain ⟨α⟩ := compStruct_of_homMk_comp_eq hfg
  obtain ⟨β⟩ := compStruct_of_homMk_comp_eq hgf
  refine ⟨⟨ArrowsOver.arrowMap g (cotensorComponentsMap g hC hc₁ hc₀ hlim₀ k hσ₁ σ₀ ht₀), ?_, ?_⟩⟩
  · rw [ArrowsOver.arrowMap_cotensorComponentsMap_comp α hC hc₀ hc₁ hc₀ hlim₀ hlim₁ hlim₀ k
      hσ₀ hσ₁ ht₁ σ₀ ht₀, ArrowsOver.arrowMap_cotensorComponentsMap_id hC hc₀ hlim₀ k hσ₀ ht₀]
  · rw [ArrowsOver.arrowMap_cotensorComponentsMap_comp β hC hc₁ hc₀ hc₁ hlim₁ hlim₀ hlim₁ k
      hσ₁ hσ₀ ht₀ σ₁ ht₁, ArrowsOver.arrowMap_cotensorComponentsMap_id hC hc₁ hlim₁ k hσ₁ ht₁]

/-- **Equivalence preservation in the slice.** If `f : x ⟶ y` is an equivalence in `C`, then the
induced pullback-factored morphism `t₀ ⟶ f^* t₁` is an isomorphism in `HomotopyCategory (C_{/x})`.
For `S = Sⁿ`, an equivalence `f : x ⟶ y` therefore induces an isomorphism `πₙ(x) ≅ f^* πₙ(y)`. -/
theorem isIso_cotensorComponentsPullbackMap {S : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (hf : IsIso (homMk f)) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    (ht₀ : IsTruncatedObject 0 t₀)
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁) :
    IsIso (cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) := by
  have hcomp : homotopyCategoryMap (overcategoryArrow (SSet.const x))
      (cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) ≫
      ArrowsOver.arrowMap f (homMk (P.overEdge t₁)) =
      ArrowsOver.arrowMap f (cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) := by
    rw [← ArrowsOver.arrowMap_comp_ofSource, cotensorComponentsPullbackMap_spec]
  have hIsoR : IsIso (ArrowsOver.arrowMap f (homMk (P.overEdge t₁))) := by
    dsimp only [ArrowsOver.arrowMap]
    rw [homotopyCategoryMap_homMk]
    have : IsIso (homMk ((P.overEdge t₁).map (ArrowsOver.toArrow f))) :=
      isIso_homMk_of_isCartesianEdge_over_isIso hf (P.overEdge t₁) (by
        rw [P.yonedaEquiv_symm_overEdge, Category.assoc, SlicePullback.overMap, pullback.lift_fst]
        exact P.isCartesianEdge_square t₁)
    infer_instance
  have hIsoTot : IsIso (ArrowsOver.arrowMap f
      (cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁)) :=
    isIso_arrowMap_cotensorComponentsMap f hf hC hc₀ hc₁ hlim₀ hlim₁ k hσ₀ ht₀ hσ₁ ht₁
  have hIsoComp : IsIso (homotopyCategoryMap (overcategoryArrow (SSet.const x))
      (cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) ≫
      ArrowsOver.arrowMap f (homMk (P.overEdge t₁))) := by
    rwa [hcomp]
  have hIsoL : IsIso (homotopyCategoryMap (overcategoryArrow (SSet.const x))
      (cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁)) :=
    IsIso.of_isIso_comp_right (homotopyCategoryMap (overcategoryArrow (SSet.const x))
      (cotensorComponentsPullbackMap f hC P hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁))
      (ArrowsOver.arrowMap f (homMk (P.overEdge t₁)))
  exact isIso_homMk_of_isIso_overcategoryArrow _ hIsoL

/-- If `f : x ⟶ y` is an equivalence in `C`, then any edge of `ArrowsOver f` representing
`cotensorComponentsMap f` is Cartesian for `ArrowsOver.toInterval f`. -/
theorem isCartesianEdge_of_homMk_eq_cotensorComponentsMap {S : SSet.{u}} {x y : C _⦋0⦌}
    (f : Edge x y) (hf : IsIso (homMk f)) (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    (ht₀ : IsTruncatedObject 0 t₀)
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁)
    (e : Edge ((ArrowsOver.ofSource f).app (op ⦋0⦌) t₀)
      ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t₁))
    (he : homMk e = cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) :
    IsCartesianEdge (ArrowsOver.toInterval f) (SSet.yonedaEquiv.symm e.edge) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
  have hIsoArr : IsIso (ArrowsOver.arrowMap f (homMk e)) := by
    rw [he]
    exact isIso_arrowMap_cotensorComponentsMap f hf hC hc₀ hc₁ hlim₀ hlim₁ k hσ₀ ht₀ hσ₁ ht₁
  have hIsoEdge : IsIso (homMk (e.map (ArrowsOver.toArrow f))) := by
    dsimp only [ArrowsOver.arrowMap] at hIsoArr
    rw [homotopyCategoryMap_homMk] at hIsoArr
    have : IsIso (homMk (e.map (ArrowsOver.toArrow f)) ≫
        eqToHom (congrArg HomotopyCategory.mk (ArrowsOver.ofTarget_toArrow_app f t₁))) :=
      IsIso.of_isIso_comp_left (eqToHom (congrArg HomotopyCategory.mk
        (ArrowsOver.ofSource_toArrow_app f t₀).symm)) _
    exact IsIso.of_isIso_comp_right (homMk (e.map (ArrowsOver.toArrow f)))
      (eqToHom (congrArg HomotopyCategory.mk (ArrowsOver.ofTarget_toArrow_app f t₁)))
  have hEquiv : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ ArrowsOver.toArrow f) := by
    rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge]
    exact (isEquivalenceEdge_of_edge_law (e.map (ArrowsOver.toArrow f))).2 hIsoEdge
  rw [IsEquivalenceEdge,
    isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1),
    Edge.mk'_edge, Equiv.symm_apply_apply] at hEquiv
  exact hEquiv.1

/-- If `f : x ⟶ y` is an equivalence in `C`, then the source (top) edge of any representative of
`cotensorComponentsMap f` is an equivalence in `C`. -/
theorem isIso_source_of_homMk_eq_cotensorComponentsMap {S : SSet.{u}} {x y : C _⦋0⦌}
    (f : Edge x y) (hf : IsIso (homMk f)) (hC : IsCartesianFibration (arrowEndpoint C 1))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
    (hlim₀ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁) (k : S _⦋0⦌)
    {t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀}
    (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
    (ht₀ : IsTruncatedObject 0 t₀)
    {σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁}
    (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
    (ht₁ : IsTruncatedObject 0 t₁)
    (e : Edge ((ArrowsOver.ofSource f).app (op ⦋0⦌) t₀)
      ((ArrowsOver.ofTarget f).app (op ⦋0⦌) t₁))
    (he : homMk e = cotensorComponentsMap f hC hc₀ hc₁ hlim₁ k hσ₀ σ₁ ht₁) :
    IsIso (homMk (e.map (ArrowsOver.source f))) := by
  have hIsoArr : IsIso (ArrowsOver.arrowMap f (homMk e)) := by
    rw [he]
    exact isIso_arrowMap_cotensorComponentsMap f hf hC hc₀ hc₁ hlim₀ hlim₁ k hσ₀ ht₀ hσ₁ ht₁
  have hIsoEdge : IsIso (homMk (e.map (ArrowsOver.toArrow f))) := by
    dsimp only [ArrowsOver.arrowMap] at hIsoArr
    rw [homotopyCategoryMap_homMk] at hIsoArr
    have : IsIso (homMk (e.map (ArrowsOver.toArrow f)) ≫
        eqToHom (congrArg HomotopyCategory.mk (ArrowsOver.ofTarget_toArrow_app f t₁))) :=
      IsIso.of_isIso_comp_left (eqToHom (congrArg HomotopyCategory.mk
        (ArrowsOver.ofSource_toArrow_app f t₀).symm)) _
    exact IsIso.of_isIso_comp_right (homMk (e.map (ArrowsOver.toArrow f)))
      (eqToHom (congrArg HomotopyCategory.mk (ArrowsOver.ofTarget_toArrow_app f t₁)))
  have hIsoSrc : IsIso (homMk ((e.map (ArrowsOver.toArrow f)).map (arrowEndpoint C 0))) := by
    rw [← homotopyCategoryMap_homMk]
    exact (mapHomotopyCategory (arrowEndpoint C 0)).map_isIso _
  exact isIso_homMk_of_edge_eq _ _ rfl hIsoSrc

end EquivalencePreservation

/-! ### Homotopy groups in an ∞-topos -/

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- **Equivalences induce isomorphisms on homotopy groups in an ∞-topos.** Let `f : x ⟶ y` be an
equivalence of an ∞-topos `X`, let `(t, b)` and `(t', b')` be `πₙ(x)` and `πₙ(y)`, and let `P` be
a pullback functor along `f`. Then there is a presentation for which the induced morphism
`πₙ(x) ⟶ f^* πₙ(y)` in `HomotopyCategory (X_{/x})` is an isomorphism preserving the basepoints. -/
theorem exists_sphereHomotopyGroupIso_of_isIso {x y : X _⦋0⦌} (f : Edge x y)
    (hf : IsIso (homMk f))
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)) {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup n k b)
    {t' : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b' : Edge (overcategoryVertex (Edge.id y)) t'} (hb' : IsSphereHomotopyGroup n k b') :
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y) (hlim₁ : IsLimitDiagram c₁)
      (σ : Edge (cotensorEvaluation c₀ hc₀ k) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (σ' : Edge (cotensorEvaluation c₁ hc₁ k) t')
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ'.edge)),
      IsLimitDiagram c₀ ∧
        IsIso (cotensorComponentsPullbackMap f hX.connectivityAmbient.isCartesianFibration P
          hc₀ hc₁ hlim₁ k hσ σ' hb'.isTruncatedObject) ∧
        homMk b ≫ cotensorComponentsPullbackMap f hX.connectivityAmbient.isCartesianFibration P
          hc₀ hc₁ hlim₁ k hσ σ' hb'.isTruncatedObject =
        P.factorOverEdge (homMk (identityArrowSquare f)) ≫
          homotopyCategoryMap P.functor (homMk b') := by
  have ht₀ := IsSphereHomotopyGroup.isTruncatedObject hb
  have ht₁ := IsSphereHomotopyGroup.isTruncatedObject hb'
  obtain ⟨c₀, κ₀, h₀, hlim₀, σ, hσ, hb₀⟩ := hb
  obtain ⟨c₁, κ₁, h₁, hlim₁, σ', hσ', hb₁⟩ := hb'
  exact ⟨c₀, c₁, h₀.inr_comp_target, h₁.inr_comp_target, hlim₁, σ, hσ, σ', hσ', hlim₀,
    isIso_cotensorComponentsPullbackMap f hf hX.connectivityAmbient.isCartesianFibration P
      _ _ hlim₀ hlim₁ k hσ ht₀ hσ' ht₁,
    cotensorComponentsPullbackMap_basePoint f hX.connectivityAmbient.isCartesianFibration P
      _ _ hlim₀ hlim₁ k hσ σ' ht₁ h₀ h₁ hb₀ hb₁⟩

end IsInfinityTopos

end

end HigherToposTheory
