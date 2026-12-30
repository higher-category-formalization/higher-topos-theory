module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionBijection
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ArrowSliceFinalLift
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionBijection
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraighteningFunctor
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceStraightening

/-!
# Yoneda representability of `etaleSliceDiagSection`

Given an ∞-topos `Z`, a final object `t : Z _⦋0⦌`, and an edge `f : Z.Edge X t`, this module
proves:

1. `homMk_straightenedEdge_of_σ1_lTopEdge`: for a 2-simplex
   `τ : Δ[2] ⟶ ambientUniversalProjection.{u + 1}.left` whose base projection factors as
   `stdSimplex.σ (1 : Fin 2) ≫ σ_base` with `σ_base` the opposite of an `LTop` edge
   `lTopEdge hp : B₀ ⟶ B₁`, the straightened edges satisfy
   `homMk E₀₁ ≫ homMk (E₁₂.map (U₂ p)) = homMk E₀₂`.
2. `bijective_postcomp_etaleSliceDiagSection`: for every object `V : (etaleSliceObj hZ t).val.1 _⦋0⦌`,
   the map `h ↦ homMk (etaleSliceDiagSection hZ f) ≫ Ho(etaleSliceMap hZ f)(h)` is a bijection
   from `Hom_{Ho((etaleSliceObj hZ t).val.1)}(etaleSliceStraightenedObj hZ f, V)` to
   `Hom_{Ho((etaleSliceObj hZ X).val.1)}(etaleSliceFinalObj hZ X, (etaleSliceMap hZ f)(V))`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open SimplicialThickening
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem mapHo_obj_mk {A B : SSet.{v}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (SSet.mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk x) =
      SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x) := rfl

private theorem homMk_ofEq_eq {C : SSet.{v}} {x y x' y' : C _⦋0⦌}
    (e : C.Edge x y) (hx : x = x') (hy : y = y') :
    SSet.HomotopyCategory.homMk (e.ofEq hx hy) =
      eqToHom (congrArg SSet.HomotopyCategory.mk hx).symm ≫ SSet.HomotopyCategory.homMk e ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hy) := by
  subst hx; subst hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private theorem homMk_map_of_homMk_eq {C D : SSet.{v}} (g : C ⟶ D) {x y : C _⦋0⦌}
    {e₁ e₂ : C.Edge x y} (h : SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂) :
    SSet.HomotopyCategory.homMk (e₁.map g) = SSet.HomotopyCategory.homMk (e₂.map g) := by
  have hM := congrArg (SSet.mapHomotopyCategory g).map h
  simpa only [SSet.mapHomotopyCategory_map_homMk] using hM

/-! ### Section 1: Straightened composition over a `σ₁`-degenerate `LTop` base 2-simplex -/

private abbrev ambHomY (p q : ambientOppositeQuasicategories.{u + 1}) : SSet.{u + 2} :=
  p ⟶[SSet.{u + 2}] q

private theorem δ0_comp_σ1_std :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
  congr 1; ext i; fin_cases i <;> rfl

private theorem δ1_comp_σ1_std :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← stdSimplex.map_comp,
    show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
      ext i; fin_cases i <;> rfl,
    CategoryTheory.Functor.map_id]

private theorem δ2_comp_σ1_std :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← stdSimplex.map_comp,
    show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by
      ext i; fin_cases i <;> rfl,
    CategoryTheory.Functor.map_id]

private theorem stdSimplex_σ1_comp_liftSimplex {A : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ A) :
    liftSimplex (stdSimplex.σ (1 : Fin 2) ≫ e) =
      stdSimplex.σ (1 : Fin 2) ≫ liftSimplex e := by
  dsimp only [liftSimplex]
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem thickening_σ1_endpointPath01 :
    thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) := by
  apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; apply SimplicialThickening.Path.ext
  ext ⟨t⟩
  simp only [thickeningVertexOfPath, thickeningEndpointPath, cosimplicialThickening,
    SimplicialThickening.functor, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    CategoryTheory.nerveMap]
  change (⟨t⟩ : ULift.{u + 2} (Fin 2)) ∈
      ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.uliftMap ''
        ({⟨0⟩, ⟨1⟩} : Set (ULift.{u + 2} (Fin 3)))) ↔
    (⟨t⟩ : ULift.{u + 2} (Fin 2)) ∈ ({⟨0⟩, ⟨1⟩} : Set (ULift.{u + 2} (Fin 2)))
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s⟩, hs | hs, ht⟩
    · have hs' : s = 0 := congrArg ULift.down hs; subst hs'
      exact Or.inl (congrArg ULift.up (congrArg ULift.down ht).symm)
    · have hs' : s = 1 := congrArg ULift.down hs; subst hs'
      exact Or.inr (congrArg ULift.up (congrArg ULift.down ht).symm)
  · rintro (ht | ht)
    · have ht' : t = 0 := congrArg ULift.down ht; subst ht'
      exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
    · have ht' : t = 1 := congrArg ULift.down ht; subst ht'
      exact ⟨⟨1⟩, Or.inr rfl, rfl⟩

private theorem σ1_base_edge01_map {B₀ B₁ : LTopStrict.{u}}
    {p : B₀.val.1 ⟶ B₁.val.1} (hp : IsInverseImageFunctor p)
    (σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hBase : σ_base = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hp).edge ≫ LTop.{u}.ι) ≫
      catInfinity.oppositeIso.hom)
    (hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = op B₁.val)
    (hb₁ : (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩ = op B₀.val)
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hσ : σ = stdSimplex.σ (1 : Fin 2) ≫ σ_base)
    {c₀ c₁ : ambientOppositeQuasicategories.{u + 1}}
    (hc₀ : c₀ = op B₁.val) (hc₁ : c₁ = op B₀.val)
    (hEq0 : (SSet.yonedaEquiv σ).obj ⟨⟨0⟩⟩ = c₀)
    (hEq1 : (SSet.yonedaEquiv σ).obj ⟨⟨1⟩⟩ = c₁) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map
        (catInfinity.homVertexEquiv c₁.unop c₀.unop
          (SSet.yonedaEquiv
            (thickeningVertexOfPath (thickeningEndpointPath
              (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
              (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
              (SSet.yonedaEquiv σ).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
              eqToHom (congrArg₂ ambHomY hEq0 hEq1)))) ≫
      eqToHom (congrArg ambVal hc₀) =
    eqToHom (congrArg ambVal hc₁) ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map p := by
  subst hc₀; subst hc₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hG : SSet.yonedaEquiv σ =
      cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2)) ≫
        SSet.yonedaEquiv σ_base := by
    rw [hσ]; exact yonedaEquiv_precomp (SimplexCategory.σ (1 : Fin 2)) σ_base
  have hSub : ∀ (F₁ F₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶
        ambientOppositeQuasicategories.{u + 1}) (hF : F₁ = F₂)
      (h0 : F₁.obj ⟨⟨0⟩⟩ = op B₁.val) (h1 : F₁.obj ⟨⟨1⟩⟩ = op B₀.val)
      (h0' : F₂.obj ⟨⟨0⟩⟩ = op B₁.val) (h1' : F₂.obj ⟨⟨1⟩⟩ = op B₀.val),
      F₁.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHomY h0 h1) =
      F₂.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHomY h0' h1') := by
    rintro _ _ rfl _ _ _ _; rfl
  have hV : thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (SSet.yonedaEquiv σ).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHomY hEq0 hEq1) =
      SSet.yonedaEquiv.symm ((catInfinity.homVertexEquiv B₀.val B₁.val).symm p) := by
    rw [hSub _ _ hG hEq0 hEq1 hb₀ hb₁]
    change thickeningVertexOfPath _ ≫
      ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
        (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫ eqToHom _ = _
    rw [← Category.assoc, ← Category.assoc, thickening_σ1_endpointPath01, Category.assoc]
    exact opLTopEdge_map_vertex hp σ_base hBase hb₀ hb₁
  rw [hV, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem σ1_base_triangleHomotopy
    (σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (b₀ : ambientOppositeQuasicategories.{u + 1})
    (hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = b₀)
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hσ : σ = stdSimplex.σ (1 : Fin 2) ≫ σ_base)
    {c₀ c₂ : ambientOppositeQuasicategories.{u + 1}}
    (hc₀ : (SSet.yonedaEquiv σ).obj ⟨⟨0⟩⟩ = c₀)
    (hc₂ : (SSet.yonedaEquiv σ).obj ⟨⟨2⟩⟩ = c₂)
    (heq0 : c₀ = b₀)
    (heq2 : c₂ = (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩) :
    triangleHomotopy (SSet.yonedaEquiv σ) hc₀ hc₂ ≫
        eqToHom (congrArg₂ ambHomY heq0 heq2) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
        eqToHom (congrArg₂ ambHomY hb₀ rfl) := by
  let b₂ := (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩
  subst heq0; subst heq2
  have hG : SSet.yonedaEquiv σ =
      cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2)) ≫
        SSet.yonedaEquiv σ_base := by
    rw [hσ]; exact yonedaEquiv_precomp (SimplexCategory.σ (1 : Fin 2)) σ_base
  have hEdgeDeg : thickeningTriangleEdge
      (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌))
      (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
      (cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) := by
    have hNat := thickeningTriangleEdge_naturality
      (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌))
      (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (SimplexCategory.σ (1 : Fin 2)).toOrderHom.uliftMap
      (show (⟨0⟩ : ULift.{u + 2} (Fin 3)) ≤ ⟨1⟩ by decide)
      (show (⟨1⟩ : ULift.{u + 2} (Fin 3)) ≤ ⟨2⟩ by decide)
    refine hNat.trans ?_
    refine (thickeningTriangleEdge_degenerate _ _ (Or.inr rfl)).trans ?_
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hSub : ∀ (F₁ F₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶
        ambientOppositeQuasicategories.{u + 1}) (hF : F₁ = F₂)
      (h0 : F₁.obj ⟨⟨0⟩⟩ = c₀) (h2 : F₁.obj ⟨⟨2⟩⟩ = b₂)
      (h0' : F₂.obj ⟨⟨0⟩⟩ = c₀) (h2' : F₂.obj ⟨⟨2⟩⟩ = b₂),
      triangleHomotopy F₁ h0 h2 = triangleHomotopy F₂ h0' h2' := by
    rintro _ _ rfl _ _ _ _; rfl
  simp only [eqToHom_refl, Category.comp_id]
  refine (hSub _ _ hG hc₀ hc₂ hb₀ rfl).trans ?_
  have hStep : (thickeningTriangleEdge
        (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌))
        (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
        ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2)) ≫
          SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)) ≫
        eqToHom (congrArg₂ ambHomY hb₀ rfl) =
      ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩)) ≫
        (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
        eqToHom (congrArg₂ ambHomY hb₀ rfl) := by
    refine congrArg (· ≫ eqToHom _) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hEdgeDeg)
  exact hStep.trans (by simp only [Category.assoc])

/-- For any 2-simplex `τ : Δ[2] ⟶ ambientUniversalProjection.{u + 1}.left` whose base projection
factors as `stdSimplex.σ (1 : Fin 2) ≫ σ_base` with `σ_base` the opposite of an `LTop` edge
`lTopEdge hp : B₀ ⟶ B₁`, the straightened edges satisfy
`homMk E₀₁ ≫ homMk (E₁₂.map (U₂ p)) = homMk E₀₂`. -/
theorem homMk_straightenedEdge_of_σ1_lTopEdge {B₀ B₁ : LTopStrict.{u}}
    {p : B₀.val.1 ⟶ B₁.val.1} (hp : IsInverseImageFunctor p)
    (σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hBase : σ_base = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hp).edge ≫ LTop.{u}.ι) ≫
      catInfinity.oppositeIso.hom)
    (hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = op B₁.val)
    (hb₁ : (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩ = op B₀.val)
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left)
    (hτ : τ ≫ ambientUniversalProjection.{u + 1}.hom = stdSimplex.σ (1 : Fin 2) ≫ σ_base)
    {a : (ambVal (op B₁.val)) _⦋0⦌} {c d : (ambVal (op B₀.val)) _⦋0⦌}
    (E₀₁ : (ambVal (op B₁.val)).Edge a
      (((SSet.uliftFunctor.{u + 2, u + 1}).map p).app (op ⦋0⦌) c))
    (E₁₂ : (ambVal (op B₀.val)).Edge c d)
    (E₀₂ : (ambVal (op B₁.val)).Edge a
      (((SSet.uliftFunctor.{u + 2, u + 1}).map p).app (op ⦋0⦌) d))
    (h₀₁ : straightenedEdge (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg ambVal
          (show (SSet.yonedaEquiv ((stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op B₁.val by
            rw [Category.assoc, hτ, ← Category.assoc]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 1)
              σ_base 0).trans hb₀)) = SSet.yonedaEquiv.symm E₀₁.edge)
    (h₁₂ : straightenedEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg ambVal
          (show (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op B₀.val by
            rw [Category.assoc, hτ, ← Category.assoc]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 1)
              σ_base 0).trans hb₁)) = SSet.yonedaEquiv.symm E₁₂.edge)
    (h₀₂ : straightenedEdge (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg ambVal
          (show (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op B₁.val by
            rw [Category.assoc, hτ, ← Category.assoc]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 1)
              σ_base 0).trans hb₀)) = SSet.yonedaEquiv.symm E₀₂.edge) :
    SSet.HomotopyCategory.homMk E₀₁ ≫
        SSet.HomotopyCategory.homMk (E₁₂.map ((SSet.uliftFunctor.{u + 2, u + 1}).map p)) =
      SSet.HomotopyCategory.homMk E₀₂ := by
  obtain ⟨a', c₁', c₂', d', F₀₂, Fα, F₀₁, F₁₂, hF₀₂, hFα, hF₀₁, hF₁₂, hSq⟩ :=
    ambientUniversal_twoSimplex_square τ
  let c₀ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩
  let c₁ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨1⟩⟩
  let c₂ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨2⟩⟩
  have hc₀ : c₀ = op B₁.val := by
    dsimp only [c₀]; rw [hτ]
    exact (yonedaEquiv_precomp_obj (SimplexCategory.σ (1 : Fin 2)) σ_base 0).trans hb₀
  have hc₁ : c₁ = op B₀.val := by
    dsimp only [c₁]; rw [hτ]
    exact (yonedaEquiv_precomp_obj (SimplexCategory.σ (1 : Fin 2)) σ_base 1).trans hb₁
  have hc₂ : c₂ = op B₀.val := by
    dsimp only [c₂]; rw [hτ]
    exact (yonedaEquiv_precomp_obj (SimplexCategory.σ (1 : Fin 2)) σ_base 2).trans hb₁
  let E₁₂p := E₁₂.map ((SSet.uliftFunctor.{u + 2, u + 1}).map p)
  have hCast : ∀ (k : ambientOppositeQuasicategories.{u + 1}) (hk : k = op B₁.val)
      {x y₁ y₂ z : (ambVal k) _⦋0⦌}
      (G₀₂ : (ambVal k).Edge x y₂) (Gα : (ambVal k).Edge y₂ z)
      (G₀₁ : (ambVal k).Edge x y₁) (G₁₂ : (ambVal k).Edge y₁ z),
      SSet.HomotopyCategory.homMk G₀₂ ≫ SSet.HomotopyCategory.homMk Gα =
        SSet.HomotopyCategory.homMk G₀₁ ≫ SSet.HomotopyCategory.homMk G₁₂ →
      (G₀₂.map (eqToHom (congrArg ambVal hk))).edge = E₀₂.edge →
      (G₀₁.map (eqToHom (congrArg ambVal hk))).edge = E₀₁.edge →
      (G₁₂.map (eqToHom (congrArg ambVal hk))).edge = E₁₂p.edge →
      (∃ w, (Gα.map (eqToHom (congrArg ambVal hk))).edge = (SSet.Edge.id w).edge) →
      SSet.HomotopyCategory.homMk E₀₁ ≫ SSet.HomotopyCategory.homMk E₁₂p =
        SSet.HomotopyCategory.homMk E₀₂ := by
    rintro _ rfl x y₁ y₂ z G₀₂ Gα G₀₁ G₁₂ hSq' h2 h01 h12 ⟨w, hw⟩
    have hw' : Gα.edge = (SSet.Edge.id w).edge := by simpa using hw
    have hSrcW := Gα.src_eq.symm.trans ((congrArg ((ambVal _).δ 1) hw').trans (SSet.Edge.id w).src_eq)
    have hTgtW := Gα.tgt_eq.symm.trans ((congrArg ((ambVal _).δ 0) hw').trans (SSet.Edge.id w).tgt_eq)
    subst hSrcW; subst hTgtW
    have hIdα : Gα = SSet.Edge.id z := SSet.Edge.ext hw'
    subst hIdα
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hSq'
    have h2' : G₀₂.edge = E₀₂.edge := by simpa using h2
    have h01' : G₀₁.edge = E₀₁.edge := by simpa using h01
    have h12' : G₁₂.edge = E₁₂p.edge := by simpa using h12
    have hx := G₀₂.src_eq.symm.trans ((congrArg ((ambVal _).δ 1) h2').trans E₀₂.src_eq)
    have hz := G₀₂.tgt_eq.symm.trans ((congrArg ((ambVal _).δ 0) h2').trans E₀₂.tgt_eq)
    have hy1 := G₀₁.tgt_eq.symm.trans ((congrArg ((ambVal _).δ 0) h01').trans E₀₁.tgt_eq)
    subst hx; subst hz; subst hy1
    have he2 : G₀₂ = E₀₂ := SSet.Edge.ext h2'
    have he01 : G₀₁ = E₀₁ := SSet.Edge.ext h01'
    have he12 : G₁₂ = E₁₂p := SSet.Edge.ext h12'
    rw [← he01, ← he12, ← he2]; exact hSq'.symm
  refine hCast c₀ hc₀ F₀₂ Fα F₀₁ F₁₂ hSq ?_ ?_ ?_ ?_
  · rw [SSet.Edge.map_edge, hF₀₂, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans, h₀₂,
      Equiv.apply_symm_apply]
  · rw [SSet.Edge.map_edge, hF₀₁, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans, h₀₁,
      Equiv.apply_symm_apply]
  · rw [SSet.Edge.map_edge, hF₁₂, ← SSet.yonedaEquiv_comp, Category.assoc]
    have hMapP := σ1_base_edge01_map hp σ_base hBase hb₀ hb₁
      (τ ≫ ambientUniversalProjection.{u + 1}.hom) hτ hc₀ hc₁ rfl rfl
    simp only [eqToHom_refl, Category.comp_id] at hMapP
    dsimp only [c₀, c₁] at hMapP
    rw [hMapP, ← Category.assoc, Category.assoc (straightenedEdge _), eqToHom_trans, h₁₂]
    dsimp only [E₁₂p]
    rw [SSet.Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · let v₀₁ : (Δ[0] : SSet.{u + 2}) ⟶ ambHomY (op B₁.val) (op B₀.val) :=
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
      eqToHom (congrArg₂ ambHomY hb₀ hb₁)
    let x₂ : (Δ[0] : SSet.{u + 2}) ⟶ ambVal c₂ :=
      straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg ambVal
          (by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
              (τ ≫ ambientUniversalProjection.{u + 1}.hom) 0))
    let z : (ambVal (op B₁.val)) _⦋0⦌ :=
      SSet.yonedaEquiv ((x₂ ≫ eqToHom (congrArg ambVal hc₂)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (catInfinity.homVertexEquiv B₀.val B₁.val (SSet.yonedaEquiv v₀₁)))
    refine ⟨z, ?_⟩
    rw [SSet.Edge.map_edge, hFα, ← SSet.yonedaEquiv_comp]
    have hTri0 := σ1_base_triangleHomotopy σ_base (op B₁.val) hb₀
      (τ ≫ ambientUniversalProjection.{u + 1}.hom) hτ rfl rfl hc₀
      (hc₂.trans hb₁.symm)
    have hTri : triangleHomotopy (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom))
          rfl rfl ≫ eqToHom (congrArg₂ ambHomY hc₀ hc₂) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ v₀₁ := by
      have hR := congrArg (· ≫ eqToHom (congrArg₂ ambHomY rfl hb₁)) hTri0
      simpa only [Category.assoc, eqToHom_trans, v₀₁] using hR
    have hActDeg : ∀ (k₀ k₂ : ambientOppositeQuasicategories.{u + 1}) (hk₀ : k₀ = op B₁.val)
        (hk₂ : k₂ = op B₀.val) (g : (Δ[1] : SSet.{u + 2}) ⟶ ambHomY k₀ k₂),
        g ≫ eqToHom (congrArg₂ ambHomY hk₀ hk₂) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ v₀₁ →
        ∀ (w : (Δ[0] : SSet.{u + 2}) ⟶ ambVal k₂),
        (lift g (stdSimplex.isTerminalObj₀.from Δ[1] ≫ w ≫
            eqToHom (ambientMarkedEvaluation_value_eq k₂).symm) ≫
          ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action k₀ k₂ ≫
          eqToHom (ambientMarkedEvaluation_value_eq k₀)) ≫
          eqToHom (congrArg ambVal hk₀) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          (w ≫ eqToHom (congrArg ambVal hk₂)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (catInfinity.homVertexEquiv B₀.val B₁.val (SSet.yonedaEquiv v₀₁)) := by
      rintro k₀ k₂ rfl rfl g hg w
      simp only [eqToHom_refl, Category.comp_id] at hg ⊢
      rw [hg]
      have hAct := ambientMarkedEvaluation_action_vertex (x := op B₁.val) (y := op B₀.val) v₀₁
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ w)
      simpa only [eqToHom_refl, Category.comp_id, Category.assoc] using hAct
    rw [hActDeg c₀ c₂ hc₀ hc₂ _ hTri x₂]
    have hσ0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) = stdSimplex.σ (0 : Fin 1) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hz : ((x₂ ≫ eqToHom (congrArg ambVal hc₂)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (catInfinity.homVertexEquiv B₀.val B₁.val (SSet.yonedaEquiv v₀₁))) =
        SSet.yonedaEquiv.symm z := (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    rw [hσ0, hz]
    exact (stdSimplex.yonedaEquiv_σ_comp (SSet.yonedaEquiv.symm z) 0).trans
      (congrArg ((ambVal (op B₁.val)).σ 0) (Equiv.apply_symm_apply _ z))

/-! ### Section 2: Yoneda representability of `etaleSliceDiagSection` -/

/-- Helper: every vertex of `fixedTargetArrowFiber (SSet.const t)` equals `fixedTargetFiberVertex b`
for an edge `b : Z.Edge Y t`. -/
private theorem exists_fixedTargetFiberVertex_eq {Z : SSet.{u + 1}} {t : Z _⦋0⦌}
    (v : (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌) :
    ∃ (Y : Z _⦋0⦌) (b : Z.Edge Y t), v = fixedTargetFiberVertex b := by
  let vArr : ((ihom (Δ[1] : SSet.{u + 1})).obj Z) _⦋0⦌ :=
    (pullback.fst (targetEval Z) (SSet.const t)).app (op ⦋0⦌) v
  let m : (Δ[1] : SSet.{u + 1}) ⟶ Z :=
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      uncurry (SSet.yonedaEquiv.symm vArr)
  let Y : Z _⦋0⦌ := (arrowEndpoint Z 0).app (op ⦋0⦌) vArr
  have hvArr : SSet.yonedaEquiv.symm vArr =
      SSet.yonedaEquiv.symm v ≫ pullback.fst (targetEval Z) (SSet.const t) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hmSrc : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.const Y := by
    dsimp only [m, Y]
    have hLift : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, Category.comp_id]; exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hLift, ← comp_evalAtVertex]
    change SSet.yonedaEquiv.symm vArr ≫ arrowEndpoint Z 0 = SSet.const _
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hmTgt : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const t := by
    dsimp only [m]
    have hLift : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, Category.comp_id]; exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hLift, ← comp_evalAtVertex]
    change SSet.yonedaEquiv.symm vArr ≫ targetEval Z = SSet.const t
    rw [hvArr, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  let b : Z.Edge Y t := SSet.Edge.mk (SSet.yonedaEquiv m)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hmSrc, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hmTgt, SSet.yonedaEquiv_const])
  refine ⟨Y, b, ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [fixedTargetFiberVertex_fst, ← hvArr]
    dsimp only [arrowVertexOfEdge]
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_curry]
    change uncurry (SSet.yonedaEquiv.symm vArr) =
      fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv m)
    rw [Equiv.symm_apply_apply]
    dsimp only [m]
    rw [← Category.assoc]
    have hId : fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
        𝟙 ((Δ[1] : SSet.{u + 1}) ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Helper: the fiber straightening equivalence `Ho(U₂(fixedTargetArrowFiber (const t))) ⥤
Ho(U₂(etaleSliceObj hZ t))`. -/
private def etaleSliceFiberHoFunctor {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (t : Z _⦋0⦌)
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory] :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).HomotopyCategory ⥤
      (ambVal (op (etaleSliceObj hZ t).val)).HomotopyCategory :=
  SSet.mapHomotopyCategory (etaleSliceFiberMap hZ t) ⋙
    straightenedFiberFunctor (etaleSliceObjPoint hZ t) ⋙
    SSet.mapHomotopyCategory (eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ t)))

private theorem isEquivalence_etaleSliceFiberHoFunctor {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) (t : Z _⦋0⦌)
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory] :
    (etaleSliceFiberHoFunctor hZ t).IsEquivalence := by
  have : (SSet.mapHomotopyCategory (etaleSliceFiberMap hZ t)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_etaleSliceFiberMap hZ t)
  have : (straightenedFiberFunctor (etaleSliceObjPoint hZ t)).IsEquivalence :=
    isEquivalence_straightenedFiberFunctor (etaleSliceObjPoint hZ t)
  have : (SSet.mapHomotopyCategory (eqToHom
      (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ t)))).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)
  dsimp only [etaleSliceFiberHoFunctor]
  infer_instance

private theorem etaleSliceFiberHoFunctor_obj {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {Y t : Z _⦋0⦌} (b : Z.Edge Y t)
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory] :
    (etaleSliceFiberHoFunctor hZ t).obj
        (SSet.HomotopyCategory.mk (ULift.up (fixedTargetFiberVertex b))) =
      SSet.HomotopyCategory.mk (ULift.up (etaleSliceStraightenedObj hZ b)) := by
  dsimp only [etaleSliceFiberHoFunctor, Functor.comp_obj]
  rw [mapHomotopyCategory_obj_mk, straightenedFiberFunctor_obj, mapHomotopyCategory_obj_mk]; rfl

/-- Helper: every object `V` of `etaleSliceObj hZ t` is isomorphic in `Ho` to
`etaleSliceStraightenedObj hZ b` for some edge `b : Y ⟶ t`. -/
private theorem exists_iso_etaleSliceStraightenedObj {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {t : Z _⦋0⦌}
    (V : (etaleSliceObj hZ t).val.1 _⦋0⦌)
    [(etaleSliceObj hZ t).val.1.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory] :
    ∃ (Y : Z _⦋0⦌) (b : Z.Edge Y t),
      Nonempty (SSet.HomotopyCategory.mk (etaleSliceStraightenedObj hZ b) ≅
        SSet.HomotopyCategory.mk V) := by
  have := isEquivalence_etaleSliceFiberHoFunctor hZ t
  obtain ⟨vU, ⟨isoU⟩⟩ := Functor.EssSurj.mem_essImage (F := etaleSliceFiberHoFunctor hZ t)
    (SSet.HomotopyCategory.mk (ULift.up V))
  rcases vU with ⟨⟨⟨y⟩⟩⟩
  obtain ⟨Y, b, hb⟩ := exists_fixedTargetFiberVertex_eq y
  subst hb
  change (etaleSliceFiberHoFunctor hZ t).obj
    (SSet.HomotopyCategory.mk (ULift.up (fixedTargetFiberVertex b))) ≅ _ at isoU
  let isoB : (SSet.HomotopyCategory.mk (ULift.up (etaleSliceStraightenedObj hZ b)) :
        (ambVal (op (etaleSliceObj hZ t).val)).HomotopyCategory) ≅
      SSet.HomotopyCategory.mk (ULift.up V) :=
    eqToIso (etaleSliceFiberHoFunctor_obj hZ b).symm ≪≫ isoU
  obtain ⟨eFwd, heFwd⟩ := exists_homMk_eq isoB.hom
  obtain ⟨eBwd, heBwd⟩ := exists_homMk_eq isoB.inv
  let eF : (etaleSliceObj hZ t).val.1.Edge (etaleSliceStraightenedObj hZ b) V :=
    SSet.Edge.mk eFwd.edge.down (congrArg ULift.down eFwd.src_eq) (congrArg ULift.down eFwd.tgt_eq)
  let eB : (etaleSliceObj hZ t).val.1.Edge V (etaleSliceStraightenedObj hZ b) :=
    SSet.Edge.mk eBwd.edge.down (congrArg ULift.down eBwd.src_eq) (congrArg ULift.down eBwd.tgt_eq)
  refine ⟨Y, b, ⟨⟨SSet.HomotopyCategory.homMk eF, SSet.HomotopyCategory.homMk eB, ?_, ?_⟩⟩⟩
  · obtain ⟨eComp, heComp⟩ := exists_homMk_eq
      (SSet.HomotopyCategory.homMk eF ≫ SSet.HomotopyCategory.homMk eB)
    rw [← heComp, ← SSet.HomotopyCategory.homMk_id]
    apply homMk_eq_of_edgeULiftUp_eq
    have hUp : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} eComp) =
        SSet.HomotopyCategory.homMk eFwd ≫ SSet.HomotopyCategory.homMk eBwd := by
      obtain ⟨hCS⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq heComp.symm
      have hCSU : (edgeULiftUp.{u + 2} eF).CompStruct (edgeULiftUp.{u + 2} eB)
          (edgeULiftUp.{u + 2} eComp) :=
        { simplex := ULift.up hCS.simplex
          d₀ := congrArg ULift.up hCS.d₀
          d₁ := congrArg ULift.up hCS.d₁
          d₂ := congrArg ULift.up hCS.d₂ }
      have hEq1 : edgeULiftUp.{u + 2} eF = eFwd := SSet.Edge.ext rfl
      have hEq2 : edgeULiftUp.{u + 2} eB = eBwd := SSet.Edge.ext rfl
      rw [← hEq1, ← hEq2]; exact (SSet.HomotopyCategory.homMk_comp_homMk hCSU).symm
    rw [hUp, heFwd, heBwd, isoB.hom_inv_id]
    exact (SSet.HomotopyCategory.homMk_id _).symm
  · obtain ⟨eComp, heComp⟩ := exists_homMk_eq
      (SSet.HomotopyCategory.homMk eB ≫ SSet.HomotopyCategory.homMk eF)
    rw [← heComp, ← SSet.HomotopyCategory.homMk_id]
    apply homMk_eq_of_edgeULiftUp_eq
    have hUp : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} eComp) =
        SSet.HomotopyCategory.homMk eBwd ≫ SSet.HomotopyCategory.homMk eFwd := by
      obtain ⟨hCS⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq heComp.symm
      have hCSU : (edgeULiftUp.{u + 2} eB).CompStruct (edgeULiftUp.{u + 2} eF)
          (edgeULiftUp.{u + 2} eComp) :=
        { simplex := ULift.up hCS.simplex
          d₀ := congrArg ULift.up hCS.d₀
          d₁ := congrArg ULift.up hCS.d₁
          d₂ := congrArg ULift.up hCS.d₂ }
      have hEq1 : edgeULiftUp.{u + 2} eF = eFwd := SSet.Edge.ext rfl
      have hEq2 : edgeULiftUp.{u + 2} eB = eBwd := SSet.Edge.ext rfl
      rw [← hEq1, ← hEq2]; exact (SSet.HomotopyCategory.homMk_comp_homMk hCSU).symm
    rw [hUp, heFwd, heBwd, isoB.inv_hom_id]
    exact (SSet.HomotopyCategory.homMk_id _).symm

private theorem etaleSliceTotalMap_edge_target_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X t : Z _⦋0⦌} (f : Z.Edge X t)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (he0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge f)) :
    (SSet.yonedaEquiv ((liftSimplex e ≫ etaleSliceTotalMap hZ) ≫
        ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨1⟩⟩ =
      op (etaleSliceObj hZ t).val := by
  let σ := (liftSimplex e ≫ etaleSliceTotalMap hZ) ≫ ambientUniversalProjection.{u + 1}.hom
  have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = stdSimplex.δ (0 : Fin 2) := by
    congr 1; ext i; fin_cases i; rfl
  have h1 : (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ σ)).obj ⟨⟨0⟩⟩ =
      (SSet.yonedaEquiv σ).obj ⟨⟨1⟩⟩ :=
    yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) σ 0
  refine h1.symm.trans ?_
  dsimp only [σ]
  rw [hδ, ← Category.assoc, ← Category.assoc, stdSimplex_δ_comp_liftSimplex,
    he0, Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
  have hP : liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge f)) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) = SSet.const (ULift.up t) := by
    dsimp only [liftSimplex]
    rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, arrowVertexOfEdge_target]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [hP]
  exact etaleSliceObjPoint_yonedaEquiv_obj hZ t

/-- Helper: build the `Fun(Δ¹, Z)` horn filler `τ` over `σ 1 ≫ f` and identify its diagonal
straightened edge with `etaleSliceTriangleSection hZ hΔ`. -/
private theorem exists_arrow_horn_filler_for_diagSection {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X Y t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (b : Z.Edge Y t)
    [Z.Quasicategory] [(etaleSliceObj hZ X).val.1.Quasicategory]
    (e' : (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex f) (fixedTargetFiberVertex b))
    (hProjF : (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0).app (op ⦋0⦌)
      (fixedTargetFiberVertex f) = X)
    (hProjB : (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0).app (op ⦋0⦌)
      (fixedTargetFiberVertex b) = Y)
    (hΔ : ((e'.map (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0)).ofEq
      hProjF hProjB).CompStruct b f) :
    ∃ (τ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
      (_hτBase : τ ≫ targetEval Z = stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge)
      (_hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge))
      (_hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const t))
      (heBase : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ targetEval Z = SSet.yonedaEquiv.symm f.edge)
      (he0 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
        SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id X)))
      (he1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
        SSet.yonedaEquiv.symm (arrowVertexOfEdge b)),
      SSet.HomotopyCategory.homMk (etaleSliceStraightenedEdge hZ f (SSet.Edge.id X) b
          (stdSimplex.δ (1 : Fin 3) ≫ τ) heBase he0 he1) =
        SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ) := by
  let projSrc : fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z) ⟶ Z :=
    pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0
  have hJoin : stdSimplex.δ (0 : Fin 2) ≫ arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge) =
      stdSimplex.δ (1 : Fin 2) ≫
        (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const t)) := by
    rw [arrowSliceDiagEdge_δ0 f, ← Category.assoc, e'.δ_one_yonedaEquiv_symm,
      fixedTargetFiberVertex_fst]
  have h01Base : arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge) ≫ targetEval Z =
      stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge) := by
    rw [arrowSliceDiagEdge_targetEval, ← Category.assoc, δ2_comp_σ1_std, Category.id_comp]
  have h12Base : (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const t)) ≫
      targetEval Z =
      stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc (stdSimplex.δ (0 : Fin 3)),
      δ0_comp_σ1_std, Category.assoc, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      ← Category.assoc, SSet.comp_const, SSet.comp_const]
  obtain ⟨τ, hτBase, hτ₂, hτ₀⟩ := exists_twoSimplex_over_innerFibration
    (isCartesianFibration_targetEval hZ).innerFibration
    (stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge)
    (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge))
    (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const t))
    hJoin h01Base h12Base
  let e := stdSimplex.δ (1 : Fin 3) ≫ τ
  have heBase : e ≫ targetEval Z = SSet.yonedaEquiv.symm f.edge := by
    dsimp only [e]; rw [Category.assoc, hτBase, ← Category.assoc, δ1_comp_σ1_std, Category.id_comp]
  have he0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id X)) := by
    dsimp only [e]; rw [← Category.assoc]
    have h11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl
    rw [h11, Category.assoc, hτ₂, arrowSliceDiagEdge_δ1 f]
  have he1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge b) := by
    dsimp only [e]; rw [← Category.assoc]
    have h01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ by fin_cases i; rfl)))
    rw [h01, Category.assoc, hτ₀, ← Category.assoc, e'.δ_zero_yonedaEquiv_symm,
      fixedTargetFiberVertex_fst]
  refine ⟨τ, hτBase, hτ₂, hτ₀, heBase, he0, he1, ?_⟩
  dsimp only [etaleSliceTriangleSection]
  refine homMk_straightenedEdge_eq_of_sourceEval_eq hZ ht f (SSet.Edge.id X) b e _ heBase _ he0 he1 _ _ ?_
  refine Eq.trans ?_ (congrArg SSet.HomotopyCategory.homMk (show ((e'.map projSrc).ofEq hProjF hProjB) = _ by
    apply SSet.Edge.ext
    change ((e'.map projSrc).ofEq hProjF hProjB).edge = SSet.yonedaEquiv _
    rw [δ1_arrowSliceTriangle_sourceEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂,
      Equiv.apply_symm_apply]))
  have hCS : (SSet.Edge.id X).CompStruct ((e'.map projSrc).ofEq hProjF hProjB)
      (edgeOfArrowSource (SSet.Edge.id X) b e he0 he1) :=
    { simplex := SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)
      d₀ := by
        change Z.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, Category.assoc]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge ≫ projSrc) =
          projSrc.app (op ⦋1⦌) e'.edge
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      d₁ := by
        change Z.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]; rfl
      d₂ := by
        change Z.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₂]
        dsimp only [arrowSliceDiagEdge]
        rw [curry_comp_arrowEndpoint, ← Category.assoc]
        have hId : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
            arrowSliceDiagMap = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext; intro i; fin_cases i <;> rfl
        rw [hId, Category.assoc, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl }
  have hC := SSet.HomotopyCategory.homMk_comp_homMk hCS
  rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at hC
  exact hC.symm

/-- Core identity: postcomposing `etaleSliceDiagSection hZ f` with the straightened image of a fiber
edge `e' : f ⟶ b` equals `etaleSliceTriangleSection hZ hΔ`. -/
private theorem homMk_etaleSliceDiagSection_comp_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X Y t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (b : Z.Edge Y t)
    [Z.Quasicategory] [(etaleSliceObj hZ t).val.1.Quasicategory]
    [(etaleSliceObj hZ X).val.1.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ X).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory]
    (e' : (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex f) (fixedTargetFiberVertex b))
    (hEdge : (etaleSliceObj hZ t).val.1.Edge
      (etaleSliceStraightenedObj hZ f) (etaleSliceStraightenedObj hZ b))
    (hhEdge : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} hEdge) =
      eqToHom (etaleSliceFiberHoFunctor_obj hZ f).symm ≫
        (etaleSliceFiberHoFunctor hZ t).map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e')) ≫
        eqToHom (etaleSliceFiberHoFunctor_obj hZ b))
    (hProjF : (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0).app (op ⦋0⦌)
      (fixedTargetFiberVertex f) = X)
    (hProjB : (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0).app (op ⦋0⦌)
      (fixedTargetFiberVertex b) = Y)
    (hΔ : ((e'.map (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0)).ofEq
      hProjF hProjB).CompStruct b f) :
    SSet.HomotopyCategory.homMk (etaleSliceDiagSection hZ f) ≫
        SSet.HomotopyCategory.homMk (hEdge.map (etaleSliceMap hZ f)) =
      SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ) := by
  let hCoEq := coherentNerveVertexEquiv_etaleSliceObjPoint hZ t
  obtain ⟨τ, hτBase, hτ₂, hτ₀, heBase, he0, he1, hTriEq⟩ :=
    exists_arrow_horn_filler_for_diagSection hZ ht f b e' hProjF hProjB hΔ
  let e := stdSimplex.δ (1 : Fin 3) ≫ τ
  rw [← hTriEq]
  obtain ⟨eComp, heComp⟩ := exists_homMk_eq
    (SSet.HomotopyCategory.homMk (etaleSliceDiagSection hZ f) ≫
      SSet.HomotopyCategory.homMk (hEdge.map (etaleSliceMap hZ f)))
  rw [← heComp]
  apply homMk_eq_of_edgeULiftUp_eq
  have hUpComp : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} eComp) =
      SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} (etaleSliceDiagSection hZ f)) ≫
        SSet.HomotopyCategory.homMk ((edgeULiftUp.{u + 2} hEdge).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ f))) := by
    obtain ⟨hCS⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq heComp.symm
    have hCSU : (edgeULiftUp.{u + 2} (etaleSliceDiagSection hZ f)).CompStruct
        ((edgeULiftUp.{u + 2} hEdge).map ((SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ f)))
        (edgeULiftUp.{u + 2} eComp) :=
      { simplex := ULift.up hCS.simplex
        d₀ := congrArg ULift.up hCS.d₀
        d₁ := congrArg ULift.up hCS.d₁
        d₂ := congrArg ULift.up hCS.d₂ }
    exact (SSet.HomotopyCategory.homMk_comp_homMk hCSU).symm
  rw [hUpComp]
  let τAmb := liftSimplex τ ≫ etaleSliceTotalMap hZ
  let σ_f := (liftSimplex (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge)) ≫
    etaleSliceTotalMap hZ) ≫ ambientUniversalProjection.{u + 1}.hom
  have hσfBase : σ_f = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)).edge ≫
        LTop.{u}.ι) ≫ catInfinity.oppositeIso.hom :=
    etaleSliceTotalMap_edge_base hZ f _ (arrowSliceDiagEdge_targetEval _)
  have hσf0 : (SSet.yonedaEquiv σ_f).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ X).val :=
    etaleSliceTotalMap_edge_source_eq hZ (SSet.Edge.id X) _ (arrowSliceDiagEdge_δ1 f)
  have hσf1 : (SSet.yonedaEquiv σ_f).obj ⟨⟨1⟩⟩ = op (etaleSliceObj hZ t).val :=
    etaleSliceTotalMap_edge_target_eq hZ f _ (arrowSliceDiagEdge_δ0 f)
  have hτAmb : τAmb ≫ ambientUniversalProjection.{u + 1}.hom =
      stdSimplex.σ (1 : Fin 2) ≫ σ_f := by
    dsimp only [τAmb, σ_f]
    rw [Category.assoc, etaleSliceTotalMap_proj,
      Category.assoc (liftSimplex (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge))),
      etaleSliceTotalMap_proj, ← Category.assoc,
      ← Category.assoc (liftSimplex (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge)))]
    have hL : liftSimplex τ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
        stdSimplex.σ (1 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm f.edge) := by
      rw [← stdSimplex_σ1_comp_liftSimplex]
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hτBase]
    have hR : liftSimplex (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
        liftSimplex (SSet.yonedaEquiv.symm f.edge) := by
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, arrowSliceDiagEdge_targetEval]
    rw [hL, hR, Category.assoc]
  let E12_raw := (straightenedFiberEdge (etaleSliceObjPoint hZ t)
      ((edgeULiftUp.{u + 2} e').map (etaleSliceFiberMap hZ t))).map
    (eqToHom (congrArg ambVal hCoEq))
  have hE12_src : ((eqToHom (congrArg ambVal hCoEq)).app (op ⦋0⦌))
      (straightenedFiberObj (etaleSliceObjPoint hZ t)
        ((etaleSliceFiberMap hZ t).app (op ⦋0⦌) (ULift.up (fixedTargetFiberVertex f)))) =
      ULift.up (etaleSliceStraightenedObj hZ f) := by apply ULift.ext; rfl
  have hE12_tgt : ((eqToHom (congrArg ambVal hCoEq)).app (op ⦋0⦌))
      (straightenedFiberObj (etaleSliceObjPoint hZ t)
        ((etaleSliceFiberMap hZ t).app (op ⦋0⦌) (ULift.up (fixedTargetFiberVertex b)))) =
      ULift.up (etaleSliceStraightenedObj hZ b) := by apply ULift.ext; rfl
  let E12 : (ambVal (op (etaleSliceObj hZ t).val)).Edge
      (ULift.up (etaleSliceStraightenedObj hZ f)) (ULift.up (etaleSliceStraightenedObj hZ b)) :=
    E12_raw.ofEq hE12_src hE12_tgt
  have hE12_eq : SSet.HomotopyCategory.homMk E12 =
      SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} hEdge) := by
    rw [hhEdge]
    dsimp only [etaleSliceFiberHoFunctor, Functor.comp_map]
    rw [SSet.mapHomotopyCategory_map_homMk, straightenedFiberFunctor_map_homMk,
      SSet.mapHomotopyCategory_map_homMk]
    exact homMk_ofEq_eq E12_raw hE12_src hE12_tgt
  have hMapE12 : SSet.HomotopyCategory.homMk ((edgeULiftUp.{u + 2} hEdge).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ f))) =
      SSet.HomotopyCategory.homMk (E12.map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ f))) :=
    homMk_map_of_homMk_eq ((SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ f))
      hE12_eq.symm
  rw [hMapE12]
  refine homMk_straightenedEdge_of_σ1_lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)
    σ_f hσfBase hσf0 hσf1 τAmb hτAmb
    (edgeULiftUp.{u + 2} (etaleSliceDiagSection hZ f)) E12
    (edgeULiftUp.{u + 2} (etaleSliceStraightenedEdge hZ f (SSet.Edge.id X) b e heBase he0 he1))
    ?_ ?_ ?_
  · have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τAmb =
        liftSimplex (arrowSliceDiagEdge (SSet.yonedaEquiv.symm f.edge)) ≫ etaleSliceTotalMap hZ := by
      dsimp only [τAmb]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₂]
    exact (straightenedEdge_congr hδ2).trans
      (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ f _ _ _ _ _ _)
  · have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τAmb =
        liftSimplex (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const t)) ≫
          etaleSliceTotalMap hZ := by
      dsimp only [τAmb]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₀]
    exact (straightenedEdge_congr hδ0).trans (straightenedEdge_fiberEdge_eq hZ e')
  · have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ τAmb =
        liftSimplex e ≫ etaleSliceTotalMap hZ := by
      dsimp only [τAmb, e]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex]
    exact (straightenedEdge_congr hδ1).trans
      (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ f _ _ _ _ _ _)

/-- Postcomposition with a section edge `α : o ⟶ p(U)` in `Ho(B)`. -/
@[expose] def postcompSectionHom {A B : SSet.{u + 1}} (p : A ⟶ B) {o : B _⦋0⦌} {U V : A _⦋0⦌}
    (α : B.Edge o (p.app (op ⦋0⦌) U))
    (h : SSet.HomotopyCategory.mk U ⟶ SSet.HomotopyCategory.mk V) :
    SSet.HomotopyCategory.mk o ⟶ SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) V) :=
  SSet.HomotopyCategory.homMk α ≫ (SSet.mapHomotopyCategory p).map h

theorem postcompSectionHom_homMk {A B : SSet.{u + 1}} (p : A ⟶ B) {o : B _⦋0⦌} {U V : A _⦋0⦌}
    (α : B.Edge o (p.app (op ⦋0⦌) U)) (e : A.Edge U V) :
    postcompSectionHom p α (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk α ≫ SSet.HomotopyCategory.homMk (e.map p) := by
  dsimp only [postcompSectionHom]
  rw [SSet.mapHomotopyCategory_map_homMk]

private theorem categoricalEquivalences_fixedTargetSourceProj {Z : SSet.{u + 1}}
    [Z.Quasicategory] {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    SSet.categoricalEquivalences
      (pullback.fst (targetEval Z) (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z) ≫ arrowEndpoint Z 0) := by
  have hTriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have hComp : overcategoryToFixedTargetArrowFiber (SSet.const t) ≫
      (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0) =
      simplicialOvercategoryProjection (SSet.const t) :=
    overcategoryToFixedTargetArrowFiber_source (SSet.const t)
  have hCompEq : SSet.categoricalEquivalences
      (overcategoryToFixedTargetArrowFiber (SSet.const t) ≫
        (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0)) := by
    rw [hComp]
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms
      (by rw [SSet.rlp_monomorphisms]; exact hTriv)
  exact SSet.categoricalEquivalences.of_precomp _ _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const t)) hCompEq

private theorem fixedTargetSourceProj_app {Z : SSet.{u + 1}} {X t : Z _⦋0⦌} (f : Z.Edge X t) :
    (pullback.fst (targetEval Z) (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z) ≫ arrowEndpoint Z 0).app
      (op ⦋0⦌) (fixedTargetFiberVertex f) = X := by
  have hY := congrArg SSet.yonedaEquiv
    (show SSet.yonedaEquiv.symm (fixedTargetFiberVertex f) ≫
        (pullback.fst (targetEval Z) (SSet.const t) ≫ arrowEndpoint Z 0) = SSet.const X by
      rw [← Category.assoc, fixedTargetFiberVertex_fst, arrowVertexOfEdge_source])
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY; exact hY

private theorem injective_postcomp_etaleSliceDiagSection_of_edge {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X Y t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (b : Z.Edge Y t)
    [Z.Quasicategory] [(etaleSliceObj hZ t).val.1.Quasicategory]
    [(etaleSliceObj hZ X).val.1.Quasicategory]
    [(fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ X).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory] :
    Function.Injective
      (postcompSectionHom (etaleSliceMap hZ f) (etaleSliceDiagSection hZ f)
        (V := etaleSliceStraightenedObj hZ b)) := by
  have := isEquivalence_etaleSliceFiberHoFunctor hZ t
  let projSrc := pullback.fst (targetEval Z) (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z) ≫ arrowEndpoint Z 0
  have : (SSet.mapHomotopyCategory projSrc).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_fixedTargetSourceProj ht)
  have hProjF := fixedTargetSourceProj_app f
  have hProjB := fixedTargetSourceProj_app b
  have hObjF := etaleSliceFiberHoFunctor_obj hZ f
  have hObjB := etaleSliceFiberHoFunctor_obj hZ b
  obtain ⟨hTriInj, -⟩ := bijective_homMk_etaleSliceTriangleSection hZ ht b f
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal ht
  intro h₁ h₂ hEq
  obtain ⟨e₁, rfl⟩ := exists_homMk_eq h₁
  obtain ⟨e₂, rfl⟩ := exists_homMk_eq h₂
  obtain ⟨u₁, hu₁⟩ := (etaleSliceFiberHoFunctor hZ t).map_surjective
    (eqToHom hObjF ≫ SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁) ≫ eqToHom hObjB.symm)
  obtain ⟨u₂, hu₂⟩ := (etaleSliceFiberHoFunctor hZ t).map_surjective
    (eqToHom hObjF ≫ SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂) ≫ eqToHom hObjB.symm)
  obtain ⟨eU₁, heU₁⟩ := exists_homMk_eq u₁
  obtain ⟨eU₂, heU₂⟩ := exists_homMk_eq u₂
  let e₁' : (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex f) (fixedTargetFiberVertex b) :=
    SSet.Edge.mk eU₁.edge.down (congrArg ULift.down eU₁.src_eq) (congrArg ULift.down eU₁.tgt_eq)
  let e₂' : (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex f) (fixedTargetFiberVertex b) :=
    SSet.Edge.mk eU₂.edge.down (congrArg ULift.down eU₂.src_eq) (congrArg ULift.down eU₂.tgt_eq)
  have hh1 : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁) =
      eqToHom hObjF.symm ≫ (etaleSliceFiberHoFunctor hZ t).map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁')) ≫
        eqToHom hObjB := by
    have : edgeULiftUp.{u + 2} e₁' = eU₁ := SSet.Edge.ext rfl
    rw [this, heU₁, hu₁]; simp
  have hh2 : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂) =
      eqToHom hObjF.symm ≫ (etaleSliceFiberHoFunctor hZ t).map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂')) ≫
        eqToHom hObjB := by
    have : edgeULiftUp.{u + 2} e₂' = eU₂ := SSet.Edge.ext rfl
    rw [this, heU₂, hu₂]; simp
  obtain ⟨hΔ₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show SSet.HomotopyCategory.homMk ((e₁'.map projSrc).ofEq hProjF hProjB) ≫
        SSet.HomotopyCategory.homMk b = SSet.HomotopyCategory.homMk f from T.hom_ext _ _)
  obtain ⟨hΔ₂⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show SSet.HomotopyCategory.homMk ((e₂'.map projSrc).ofEq hProjF hProjB) ≫
        SSet.HomotopyCategory.homMk b = SSet.HomotopyCategory.homMk f from T.hom_ext _ _)
  rw [postcompSectionHom_homMk, postcompSectionHom_homMk] at hEq
  have hTriEq : SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₁) =
      SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₂) :=
    (homMk_etaleSliceDiagSection_comp_eq hZ ht f b e₁' e₁ hh1 hProjF hProjB hΔ₁).symm.trans
      (hEq.trans (homMk_etaleSliceDiagSection_comp_eq hZ ht f b e₂' e₂ hh2 hProjF hProjB hΔ₂))
  have hgEq := hTriInj _ _ hΔ₁ hΔ₂ hTriEq
  have hMapEq : (SSet.mapHomotopyCategory projSrc).map (SSet.HomotopyCategory.homMk e₁') =
      (SSet.mapHomotopyCategory projSrc).map (SSet.HomotopyCategory.homMk e₂') := by
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    have hCast : ∀ {x y : Z _⦋0⦌} (hx : x = X) (hy : y = Y) (a₁ a₂ : Z.Edge x y),
        SSet.HomotopyCategory.homMk (a₁.ofEq hx hy) =
          SSet.HomotopyCategory.homMk (a₂.ofEq hx hy) →
        SSet.HomotopyCategory.homMk a₁ = SSet.HomotopyCategory.homMk a₂ := by
      rintro _ _ rfl rfl _ _ h; exact h
    exact hCast hProjF hProjB _ _ hgEq
  have he'Eq : SSet.HomotopyCategory.homMk e₁' = SSet.HomotopyCategory.homMk e₂' :=
    (SSet.mapHomotopyCategory projSrc).map_injective hMapEq
  have he'EqU := homMk_edgeULiftUp_eq he'Eq
  apply homMk_eq_of_edgeULiftUp_eq
  rw [hh1, hh2, he'EqU]

private theorem surjective_postcomp_etaleSliceDiagSection_of_edge {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X Y t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (b : Z.Edge Y t)
    [Z.Quasicategory] [(etaleSliceObj hZ t).val.1.Quasicategory]
    [(etaleSliceObj hZ X).val.1.Quasicategory]
    [(fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ t).val)).Quasicategory]
    [(ambVal (op (etaleSliceObj hZ X).val)).Quasicategory]
    [(pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory] :
    Function.Surjective
      (postcompSectionHom (etaleSliceMap hZ f) (etaleSliceDiagSection hZ f)
        (V := etaleSliceStraightenedObj hZ b)) := by
  have := isEquivalence_etaleSliceFiberHoFunctor hZ t
  let projSrc := pullback.fst (targetEval Z) (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z) ≫ arrowEndpoint Z 0
  have : (SSet.mapHomotopyCategory projSrc).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_fixedTargetSourceProj ht)
  have hProjF := fixedTargetSourceProj_app f
  have hProjB := fixedTargetSourceProj_app b
  have hObjF := etaleSliceFiberHoFunctor_obj hZ f
  have hObjB := etaleSliceFiberHoFunctor_obj hZ b
  obtain ⟨-, hTriSurj⟩ := bijective_homMk_etaleSliceTriangleSection hZ ht b f
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal ht
  intro β
  obtain ⟨g, hΔ, hgβ⟩ := hTriSurj β
  obtain ⟨uF, huF⟩ := (SSet.mapHomotopyCategory projSrc).map_surjective
    (eqToHom ((mapHo_obj_mk projSrc _).trans (congrArg SSet.HomotopyCategory.mk hProjF)) ≫
      SSet.HomotopyCategory.homMk g ≫
      eqToHom ((mapHo_obj_mk projSrc _).trans (congrArg SSet.HomotopyCategory.mk hProjB)).symm)
  obtain ⟨e', he'⟩ := exists_homMk_eq uF
  have hgEq : SSet.HomotopyCategory.homMk ((e'.map projSrc).ofEq hProjF hProjB) =
      SSet.HomotopyCategory.homMk g := by
    rw [← he', SSet.mapHomotopyCategory_map_homMk] at huF
    have hCast : ∀ {x y : Z _⦋0⦌} (hx : x = X) (hy : y = Y) (a : Z.Edge x y),
        SSet.HomotopyCategory.homMk a =
          eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫ SSet.HomotopyCategory.homMk g ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hy).symm →
        SSet.HomotopyCategory.homMk (a.ofEq hx hy) = SSet.HomotopyCategory.homMk g := by
      rintro _ _ rfl rfl a ha
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ha
      exact ha
    exact hCast hProjF hProjB _ huF
  obtain ⟨hU, hhU⟩ := exists_homMk_eq
    (eqToHom hObjF.symm ≫ (etaleSliceFiberHoFunctor hZ t).map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e')) ≫
      eqToHom hObjB)
  let hEdge : (etaleSliceObj hZ t).val.1.Edge
      (etaleSliceStraightenedObj hZ f) (etaleSliceStraightenedObj hZ b) :=
    SSet.Edge.mk hU.edge.down (congrArg ULift.down hU.src_eq) (congrArg ULift.down hU.tgt_eq)
  have hhEdge : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} hEdge) =
      eqToHom hObjF.symm ≫ (etaleSliceFiberHoFunctor hZ t).map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e')) ≫
        eqToHom hObjB := by
    have : edgeULiftUp.{u + 2} hEdge = hU := SSet.Edge.ext rfl
    rw [this, hhU]
  obtain ⟨hΔ'⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show SSet.HomotopyCategory.homMk ((e'.map projSrc).ofEq hProjF hProjB) ≫
        SSet.HomotopyCategory.homMk b = SSet.HomotopyCategory.homMk f from T.hom_ext _ _)
  refine ⟨SSet.HomotopyCategory.homMk hEdge, ?_⟩
  rw [postcompSectionHom_homMk,
    homMk_etaleSliceDiagSection_comp_eq hZ ht f b e' hEdge hhEdge hProjF hProjB hΔ',
    homMk_etaleSliceTriangleSection_eq_of_homMk_eq hZ ht hΔ' hΔ hgEq, hgβ]

private theorem bijective_postcompSectionHom_of_iso {A B : SSet.{u + 1}} (p : A ⟶ B)
    {o : B _⦋0⦌} {U V₁ V₂ : A _⦋0⦌} (α : B.Edge o (p.app (op ⦋0⦌) U))
    (isoV : SSet.HomotopyCategory.mk V₁ ≅ SSet.HomotopyCategory.mk V₂)
    (h1 : Function.Bijective (postcompSectionHom p α (V := V₁))) :
    Function.Bijective (postcompSectionHom p α (V := V₂)) := by
  let eDom : (SSet.HomotopyCategory.mk U ⟶ SSet.HomotopyCategory.mk V₁) ≃
      (SSet.HomotopyCategory.mk U ⟶ SSet.HomotopyCategory.mk V₂) :=
    { toFun := fun h ↦ h ≫ isoV.hom
      invFun := fun h ↦ h ≫ isoV.inv
      left_inv := fun h ↦ by simp
      right_inv := fun h ↦ by simp }
  let mapIso : SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) V₁) ≅
      SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) V₂) :=
    eqToIso (mapHo_obj_mk p V₁).symm ≪≫
      (SSet.mapHomotopyCategory p).mapIso isoV ≪≫
      eqToIso (mapHo_obj_mk p V₂)
  let eCod : (SSet.HomotopyCategory.mk o ⟶ SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) V₁)) ≃
      (SSet.HomotopyCategory.mk o ⟶ SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) V₂)) :=
    { toFun := fun k ↦ k ≫ mapIso.hom
      invFun := fun k ↦ k ≫ mapIso.inv
      left_inv := fun k ↦ by dsimp only; rw [Category.assoc, mapIso.hom_inv_id, Category.comp_id]
      right_inv := fun k ↦ by dsimp only; rw [Category.assoc, mapIso.inv_hom_id, Category.comp_id] }
  have hEqFun : postcompSectionHom p α (V := V₂) =
      eCod ∘ postcompSectionHom p α (V := V₁) ∘ eDom.symm := by
    funext h
    dsimp only [postcompSectionHom, mapIso, Function.comp_apply, eCod, eDom, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp,
      isoV.inv_hom_id]
  rw [hEqFun]
  exact eCod.bijective.comp (h1.comp eDom.symm.bijective)

/-- **Yoneda representability of `etaleSliceDiagSection`:** for any ∞-topos `Z`, final object
`t : Z _⦋0⦌`, edge `f : Z.Edge X t`, and object `V : (etaleSliceObj hZ t).val.1 _⦋0⦌`,
postcomposition with `etaleSliceDiagSection hZ f` via `etaleSliceMap hZ f` is a bijection
`Hom_{Ho((etaleSliceObj hZ t).val.1)}(etaleSliceStraightenedObj hZ f, V) ≃
 Hom_{Ho((etaleSliceObj hZ X).val.1)}(etaleSliceFinalObj hZ X, (etaleSliceMap hZ f)(V))`. -/
theorem bijective_postcomp_etaleSliceDiagSection {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (V : (etaleSliceObj hZ t).val.1 _⦋0⦌) :
    Function.Bijective
      (postcompSectionHom (etaleSliceMap hZ f) (etaleSliceDiagSection hZ f) (V := V)) := by
  have := hZ.quasicategory_ambient
  have := (etaleSliceObj hZ t).property.quasicategory_ambient
  have := (etaleSliceObj hZ X).property.quasicategory_ambient
  have : (ambVal (op (etaleSliceObj hZ t).val)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (etaleSliceObj hZ t).val.2
  have : (ambVal (op (etaleSliceObj hZ X).val)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (etaleSliceObj hZ X).val.2
  have : InnerFibration (pullback.snd (targetEval Z) (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_targetEval hZ)).innerFibration
  have : (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval Z) _)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : InnerFibration (pullback.snd ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_ambientUniversalProjection.{u + 1}).innerFibration
  have : (pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ t)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨Y, b, ⟨isoV⟩⟩ := exists_iso_etaleSliceStraightenedObj hZ V
  exact bijective_postcompSectionHom_of_iso (etaleSliceMap hZ f) (etaleSliceDiagSection hZ f) isoV
    ⟨injective_postcomp_etaleSliceDiagSection_of_edge hZ ht f b,
     surjective_postcomp_etaleSliceDiagSection_of_edge hZ ht f b⟩

end

end HigherToposTheory.EtaleRepresentableUniversal
