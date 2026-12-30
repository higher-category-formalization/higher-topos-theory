module

public import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailureComplete
public import HigherToposTheory.Chapter7.ToposShape.PrintedLocalSystemsAdjunction

import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.SpacesEdges
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.ToposShape.CoherentShapeComparison
import all HigherToposTheory.Chapter2.FiberInitialSections
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter6.UniversalArrows

/-!
# Unconditional failure of the shape counit for Pro-spaces (HTT Warning 7.1.6.16)

Complete, unconditional formalization of
[HTT Warning 7.1.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
(April 9, 2017, printed p. 716; Hub `#3913`, `#5376`) on the mounted printed shape /
local-systems adjunction `coherentShapeFunctor ⊣ coherentLocalSystemsFunctor` of
HTT Remark 7.1.6.15 (`HigherToposTheory.ToposShape.PrintedLocalSystemsAdjunction`).

## Main results

1. **`tailGermSpaces` is not the shape of any ∞-topos (`not_areHomotopic_tailGermSpaces_shapeFunctor`)**:
   for every ∞-topos `X : SSet.{u + 1}` and geometric morphism `q : GeometricMorphism.{u, u + 1} X spaces.{u}`,
   the tail-germ Pro-space `tailGermSpaces.{u}` is not homotopic to `q.inverseImage ≫ q.pushforward`.
   Following `@Yonoha`'s proof route, an equivalence `tailGermSpaces ≃ q_* q^*` transports the
   diagonal tail germ `[k ↦ k] ∈ P(ℕ)` to a global section `t : q^*(1) ⟶ q^*(ℕ)` that factors up
   to homotopy through `q^*(D_n)` (`D_n = {k ≥ n}`) for every `n : ℕ`. Pulling back the filtered
   colimit cone `colim_n q^*(A_n) ≃ q^*(ℕ)` (`A_n = {k < n}`) along `t` by universal colimits in `X`
   produces a colimit cone `W_n ⟶ q^*(1)` in `X`. Testing against the characteristic map
   `χ_n : ℕ → Bool` (`false` on `A_n`, `true` on `D_n`) and the `q^*`-preserved empty pullback of
   `false, true : 1 ⟶ Bool` yields a morphism `W_n ⟶ q^*(∅)` in `h(X)` for every `n`. By strict
   initiality of `X`, every `W_n` is initial, so their colimit `q^*(1)` is initial in `X`,
   forcing a point in `q_* q^*(∅) ≃ tailGermSpaces(∅)` and contradicting
   `tailGermSpaces_empty_isEmpty`.
2. **Non-representability in `h(Pro(𝒮))` and `h(RTop)`**:
   - `not_nonempty_iso_toposShape_tailGermProVertex`: `tailGermProVertex.{u}` is not isomorphic in
     `h(ToposShape.proSpaces.{u})` to `toposShape q` for any geometric morphism `q : X ⟶ 𝒮`.
   - `not_nonempty_iso_coherentShapeFunctor_tailGermProVertex`: `ULift.up tailGermProVertex.{u}`
     is not isomorphic in `h(ToposShape.proSpacesLifted.{u})` to `coherentShapeFunctor(𝒳)` for any
     ∞-topos vertex `𝒳 : rTop.{u}`.
3. **Unconditional counit failure on the mounted 7.1.6.15 adjunction**:
   - `not_isIso_edge_to_tailGermProVertex` and `not_isIso_coherentLocalSystems_counit_tailGerm`:
     at `X̂_tail = ULift.up tailGermProVertex.{u}`, no edge
     `coherentShapeFunctor(coherentLocalSystemsFunctor(X̂_tail)) ⟶ X̂_tail` — and in particular no
     universal counit component `homEdge ε X̂_tail` of
     `coherentShapeFunctor ⊣ coherentLocalSystemsFunctor` — is an isomorphism in
     `h(ToposShape.proSpacesLifted.{u})`.
4. **Positive representable contrast on the same 7.1.6.15 counit**:
   - `isIso_coherentLocalSystems_counit_representable`: for every space `K : spaces.{u}`, every
     universal counit component `homEdge ε (spacesToProSpacesLifted(ULift.up K))` of
     `coherentShapeFunctor ⊣ coherentLocalSystemsFunctor` IS an isomorphism in
     `h(ToposShape.proSpacesLifted.{u})`.
5. **Bundled HTT Warning 7.1.6.16 (`htt_7_1_6_16`)**: combines the mounted 7.1.6.15 adjunction
   `coherentLocalSystems_printedAdjunction`, the representable counit equivalence, and the
   unconditional non-equivalence of the counit at `X̂_tail` (together with its printed
   local-systems limit cone presentation).

## Attribution

- Proof that `tailGermSpaces` is not the shape of any ∞-topos (via the prefix colimit pullback,
  characteristic-map square into `Bool`, strict initiality, and contradiction with
  `tailGermSpaces_empty_isEmpty`) adapted from Keima Akasaka (`@Yonoha`),
  [Hub #3913#issuecomment-8171997097](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3913#issuecomment-8171997097).
- Reuses `tailGermSpaces`, `tailGermSpaces_empty_isEmpty`, and `tailGermProVertex` from
  `ProSpaceShapeCounitFailure` and `ProSpaceShapeCounitFailureComplete`, and the mounted 7.1.6.15
  adjunction `coherentLocalSystems_printedAdjunction` from
  `ToposShape.PrintedLocalSystemsAdjunction` (Book `#2633` / Hub `#5348`).
-/

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory.ProSpaceShapeCounitFailure
open HigherToposTheory.ProSpaceShapeCounitFailureComplete
open HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ProSpaceShapeCounitFailureUnconditional

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

private abbrev liftedRightConeIsoNat :
    UL.{u}.obj (nerve (OrdinaryRightCone (ULift.{u} ℕ))) ≅
      simplicialRightCone (UL.{u}.obj (nerve (ULift.{u} ℕ))) :=
  UL.{u}.mapIso (OrdinaryRightCone.nerveIso (ULift.{u} ℕ)) ≪≫
    uliftJoinStdIso.{u, u + 1} (nerve (ULift.{u} ℕ)) ⦋0⦌

private theorem liftedRightConeIsoNat_base :
    UL.{u}.map (nerveMap (OrdinaryRightCone.incl (ULift.{u} ℕ))) ≫
        liftedRightConeIsoNat.{u}.hom =
      simplicialRightConeDiagram.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) := by
  rw [liftedRightConeIsoNat, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_base]
  exact uliftJoinStdIso_inl _ _

private theorem liftedRightConeIsoNat_apex :
    (SSet.const (ULift.up (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{u} ℕ)))) :
        (Δ[0] : SSet.{u + 1}) ⟶ UL.{u}.obj (nerve (OrdinaryRightCone (ULift.{u} ℕ)))) ≫
        liftedRightConeIsoNat.{u}.hom =
      simplicialRightConePoint.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) := by
  have h1 : (SSet.const (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{u} ℕ))) :
        (Δ[0] : SSet.{u}) ⟶ nerve (OrdinaryRightCone (ULift.{u} ℕ))) ≫
      (OrdinaryRightCone.nerveIso (ULift.{u} ℕ)).hom =
      simplicialRightConePoint.app (nerve (ULift.{u} ℕ)) :=
    OrdinaryRightCone.nerveIso_hom_apex (ULift.{u} ℕ)
  have h2 : UL.{u}.map (SSet.const (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{u} ℕ))) :
        (Δ[0] : SSet.{u}) ⟶ nerve (OrdinaryRightCone (ULift.{u} ℕ))) =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        (SSet.const (ULift.up (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{u} ℕ)))) :
          (Δ[0] : SSet.{u + 1}) ⟶ UL.{u}.obj (nerve (OrdinaryRightCone (ULift.{u} ℕ)))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [liftedRightConeIsoNat, Iso.trans_hom, Functor.mapIso_hom, uliftJoinStdIso, Iso.trans_hom]
  rw [← cancel_epi (uliftStdIso.{u, u + 1} ⦋0⦌).hom]
  rw [← Category.assoc, ← h2, ← Category.assoc, ← Functor.map_comp, h1]
  have h3 : UL.{u}.map (simplicialRightConePoint.app (nerve (ULift.{u} ℕ))) ≫
      (uliftJoinIso.{u, u + 1} (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})).hom =
      simplicialJoinInr (UL.{u}.obj (nerve (ULift.{u} ℕ))) (UL.{u}.obj (Δ[0] : SSet.{u})) :=
    uliftJoinIso_inr _ _
  rw [← Category.assoc, h3]
  exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso.{u, u + 1} ⦋0⦌).hom

private theorem rightConeLeg_δ_one {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
      (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) ≫ simplicialRightConeDiagram.app K := by
  change stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map ((SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) ×ₘ
      𝟙 (Δ[0] : SSet.{u + 1})) = _
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg (stdSimplex.{u + 1}.map) (show SimplexCategory.δ (1 : Fin 2) =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ from by decide)
  rw [← Category.assoc, h1, simplicialJoinInl_naturality]
  rfl

private theorem rightConeLeg_δ_zero {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg k = simplicialRightConePoint.app K := by
  change stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map ((SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) ×ₘ
      𝟙 (Δ[0] : SSet.{u + 1})) = _
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    exact congrArg (stdSimplex.{u + 1}.map) (show SimplexCategory.δ (0 : Fin 2) =
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ from by decide)
  rw [← Category.assoc, h0, simplicialJoinInr_naturality, Category.id_comp]
  rfl

/-! ### Section 1: Strict initiality and colimits of initial objects in an ∞-topos -/

section InitialColimits

private theorem hasUniversalColimits_empty {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    HasUniversalColimitsOfShape (⊥_ SSet.{u + 1}) X := by
  have : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := by
    intro d
    have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
      ⟨fun x ↦ PEmpty.elim
        ((initial.to ((Functor.const _).obj (PEmpty : Type (u + 1)))).app d x)⟩
    infer_instance
  exact hX.hasSmallUniversalColimits _

/-- Strict initiality in the homotopy category of an ∞-topos: any object admitting a morphism in
`h(X)` to an initial object is itself initial. -/
theorem isInitial_of_hom_to_isInitial {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {w z : X _⦋0⦌} (hz : IsInitial X z)
    (f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk z) : IsInitial X w := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom f
  have h0 : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = w := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact g.src_eq
  have h1 : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z := by
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact g.tgt_eq
  exact h0 ▸ isInitial_of_edge_to_isInitial (hasUniversalColimits_empty hX)
    (SSet.yonedaEquiv.symm g.edge) (h1.symm ▸ hz)

private theorem isInitial_of_iso_sset {A B : SSet.{u + 1}} (e : A ≅ B) {x : A _⦋0⦌}
    (hx : IsInitial A x) : IsInitial B (e.hom.app (op ⦋0⦌) x) := by
  rw [isInitial_iff_isFinal_op] at hx ⊢
  exact hx.map_iso (SSet.opFunctor.mapIso e)

private theorem isFiberInitial_toPoint_of_isInitial {X : SSet.{u + 1}} [X.Quasicategory]
    {e : X _⦋0⦌} (he : IsInitial X e) :
    IsFiberInitial (stdSimplex.isTerminalObj₀.from X) e := by
  let p : X ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from X
  let b := p.app (op ⦋0⦌) e
  let iso : X ≅ pullback p (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) :=
    ⟨pullback.lift (𝟙 X) p (stdSimplex.isTerminalObj₀.hom_ext _ _), pullback.fst _ _,
      pullback.lift_fst _ _ _, by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hpt : iso.hom.app (op ⦋0⦌) e = strictFiberVertex p e rfl := by
    have h : SSet.const e ≫ iso.hom = pullback.lift (SSet.const e) (𝟙 _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [strictFiberVertex, ← h, SSet.const_comp, SSet.yonedaEquiv_const]
  refine (isFiberInitial_iff p (x := e) rfl).2 ?_
  rw [← hpt]
  exact isInitial_of_iso_sset iso he

/-- **Colimits of initial objects in an ∞-topos are initial** (for `ℕ`-indexed cones).
If `p : (UL(N(ℕ)))^▷ ⟶ X` is a colimit diagram in an ∞-topos `X` whose base vertices are all
initial in `X`, and `X` has an initial object `I`, then the apex of `p` is initial in `X`. -/
private theorem isInitial_apex_of_isColimitDiagram_nat_of_forall_isInitial {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (p : simplicialRightCone (UL.{u}.obj (nerve (ULift.{u} ℕ))) ⟶ X)
    (hp : IsColimitDiagram p)
    (hAll : ∀ k : (UL.{u}.obj (nerve (ULift.{u} ℕ))) _⦋0⦌,
      IsInitial X ((simplicialRightConeDiagram.app _ ≫ p).app (op ⦋0⦌) k))
    {I : X _⦋0⦌} (hI : IsInitial X I) :
    IsInitial X (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ p)) := by
  classical
  have : ∀ x y : OrdinaryRightCone (ULift.{u} ℕ), Subsingleton (x ⟶ y) := by
    rintro (a | a) (b | b)
    · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
    · exact ⟨fun _ _ ↦ rfl⟩
    · exact ⟨fun f _ ↦ PEmpty.elim f⟩
    · exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
  let : X.Quasicategory := hX.quasicategory_ambient
  let K := UL.{u}.obj (nerve (ULift.{u} ℕ))
  let B := UL.{u}.obj (nerve (OrdinaryRightCone (ULift.{u} ℕ)))
  let incl : K ⟶ B := UL.{u}.map (nerveMap (OrdinaryRightCone.incl (ULift.{u} ℕ)))
  let apexV : B _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{u} ℕ)))
  let S₁ : B.Subcomplex := Subcomplex.range incl
  let S₂ : B.Subcomplex := Subcomplex.range (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let A : B.Subcomplex := S₁ ⊔ S₂
  have hS₁_mem : ∀ {d : SimplexCategoryᵒᵖ} (σ : B.obj d),
      σ ∈ S₁.obj d ↔ ∀ i, ∃ n, σ.down.obj i = Join.left n := by
    intro d σ
    constructor
    · rintro ⟨τ, rfl⟩ i
      exact ⟨τ.down.obj i, rfl⟩
    · intro h
      let τ : ComposableArrows (ULift.{u} ℕ) d.unop.len :=
        { obj := fun i ↦ (h i).choose
          map := fun {i j} hij ↦ by
            have h1 := (h i).choose_spec
            have h2 := (h j).choose_spec
            have hf : Join.left (h i).choose ⟶ Join.left (h j).choose :=
              eqToHom h1.symm ≫ σ.down.map hij ≫ eqToHom h2
            exact hf.down
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      refine ⟨ULift.up τ, ?_⟩
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun i ↦ (h i).choose_spec.symm)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hS₂_mem : ∀ {d : SimplexCategoryᵒᵖ} (σ : B.obj d),
      σ ∈ S₂.obj d ↔ ∀ i, σ.down.obj i = OrdinaryRightCone.apex (ULift.{u} ℕ) := by
    intro d σ
    constructor
    · rintro ⟨τ, rfl⟩ i
      rfl
    · intro h
      refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), ?_⟩
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun i ↦ (h i).symm)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hDisj : ∀ {d} (σ : B.obj d), σ ∈ S₁.obj d → σ ∈ S₂.obj d → False := by
    intro d σ h1 h2
    obtain ⟨n, hn⟩ := (hS₁_mem σ).1 h1 0
    have ha := (hS₂_mem σ).1 h2 0
    rw [hn] at ha
    cases ha
  let pB : B ⟶ X := liftedRightConeIsoNat.{u}.hom ≫ p
  let f : (A : SSet.{u + 1}) ⟶ X := by
    classical
    refine
      { app := fun d ↦ ↾fun x ↦
          if hx : x.1 ∈ S₁.obj d then pB.app d x.1
          else (SSet.const I : B ⟶ X).app d x.1
        naturality := fun {d e} θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ }
    change (if hx' : B.map θ x.1 ∈ S₁.obj e then pB.app e (B.map θ x.1)
        else (SSet.const I : B ⟶ X).app e (B.map θ x.1)) =
      X.map θ (if hx : x.1 ∈ S₁.obj d then pB.app d x.1
        else (SSet.const I : B ⟶ X).app d x.1)
    by_cases hx : x.1 ∈ S₁.obj d
    · have hx' : B.map θ x.1 ∈ S₁.obj e := S₁.map θ hx
      simp only [hx, hx', ↓reduceDIte]
      exact ConcreteCategory.congr_hom (pB.naturality θ) x.1
    · have hx2 : x.1 ∈ S₂.obj d := by
        rcases x.2 with h1 | h2
        · exact (hx h1).elim
        · exact h2
      have hx2' : B.map θ x.1 ∈ S₂.obj e := S₂.map θ hx2
      have hx' : B.map θ x.1 ∉ S₁.obj e := fun h1 ↦ hDisj _ h1 hx2'
      simp only [hx, hx', ↓reduceDIte]
      exact ConcreteCategory.congr_hom ((SSet.const I : B ⟶ X).naturality θ) x.1
  have h0 : ∀ x : B _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := by
    intro x
    cases h : x.down.obj 0 with
    | left n =>
      left
      refine (hS₁_mem x).2 fun i ↦ ?_
      rw [Fin.eq_zero i]
      exact ⟨n, h⟩
    | right r =>
      right
      refine (hS₂_mem x).2 fun i ↦ ?_
      rw [Fin.eq_zero i, h]
      congr 1
      apply ULift.ext
      exact Fin.eq_zero r.down
  let ptX : X ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from X
  have hpCart : IsCartesianFibration ptX := MarkedSSet.isCartesianFibration_toPoint X
  let sq : CommSq f A.ι ptX (stdSimplex.isTerminalObj₀.from B) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hSurj : Function.Surjective (A.ι.app (op ⦋0⦌)) := fun x ↦ ⟨⟨x, h0 x⟩, rfl⟩
  have hCells : ∀ (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell A.ι (d + 1)),
      ∃ a : (A : SSet.{u + 1}) _⦋0⦌,
        A.ι.app (op ⦋0⦌) a =
          ((boundary (d + 1)).ι ≫ c.map).app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.boundaryFirstVertex d) ∧
        IsFiberInitial ptX (f.app (op ⦋0⦌) a) := by
    intro d c
    have hnot : c.simplex ∉ A.obj (op ⦋d + 1⦌) := fun hmem ↦ c.notMem ⟨⟨c.simplex, hmem⟩, rfl⟩
    let v0 : B _⦋0⦌ := B.map (⦋0⦌.const ⦋d + 1⦌ 0).op c.simplex
    have hv0_mem : v0 ∈ S₁.obj (op ⦋0⦌) := by
      cases hobj : c.simplex.down.obj 0 with
      | left n =>
        refine (hS₁_mem v0).2 fun i ↦ ?_
        exact ⟨n, hobj⟩
      | right r =>
        exfalso
        apply hnot
        right
        refine (hS₂_mem c.simplex).2 fun i ↦ ?_
        have hmor : c.simplex.down.obj 0 ⟶ c.simplex.down.obj i :=
          c.simplex.down.map (homOfLE (Fin.zero_le i))
        rw [hobj] at hmor
        cases htarget : c.simplex.down.obj i with
        | left _ =>
          rw [htarget] at hmor
          exact PEmpty.elim hmor
        | right r' =>
          congr 1
          apply ULift.ext
          exact Fin.eq_zero r'.down
    obtain ⟨k, hk⟩ : ∃ k, incl.app (op ⦋0⦌) k = v0 := hv0_mem
    refine ⟨⟨v0, h0 v0⟩, ?_, ?_⟩
    · change v0 = c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have hmap : c.map = SSet.yonedaEquiv.symm c.simplex := rfl
      rw [hmap]
      change B.map (⦋0⦌.const ⦋d + 1⦌ 0).op c.simplex =
        B.map (stdSimplex.objEquiv.{u + 1} (stdSimplex.obj₀Equiv.{u + 1}.symm
          (0 : Fin (d + 2)))).op c.simplex
      congr 2
    · have hfval : f.app (op ⦋0⦌) ⟨v0, h0 v0⟩ =
          (simplicialRightConeDiagram.app K ≫ p).app (op ⦋0⦌) k := by
        have hv0_in : v0 ∈ S₁.obj (op ⦋0⦌) := ⟨k, hk⟩
        change (if hx : v0 ∈ S₁.obj (op ⦋0⦌) then pB.app (op ⦋0⦌) v0
          else (SSet.const I : B ⟶ X).app (op ⦋0⦌) v0) = _
        simp only [hv0_in, ↓reduceDIte]
        rw [← hk]
        change (incl ≫ liftedRightConeIsoNat.{u}.hom ≫ p).app (op ⦋0⦌) k = _
        rw [← Category.assoc, liftedRightConeIsoNat_base]
        rfl
      rw [hfval]
      exact isFiberInitial_toPoint_of_isInitial (hAll k)
  obtain ⟨fill⟩ := (hasLift_of_fiberInitial_cellVertices hpCart sq hSurj hCells).exists_lift
  let c : simplicialRightCone K ⟶ X := liftedRightConeIsoNat.{u}.inv ≫ fill.l
  have hc_base : simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ p := by
    have h1 : incl ≫ fill.l = incl ≫ pB := by
      have hsub : Subcomplex.lift incl (by rintro d _ ⟨x, rfl⟩; exact Or.inl ⟨x, rfl⟩) ≫ A.ι =
          incl := Subcomplex.lift_ι _ _
      rw [← hsub, Category.assoc, fill.fac_left]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have hx : incl.app d x ∈ S₁.obj d := ⟨x, rfl⟩
      change (if h : incl.app d x ∈ S₁.obj d then pB.app d (incl.app d x)
        else (SSet.const I : B ⟶ X).app d (incl.app d x)) = pB.app d (incl.app d x)
      simp only [hx, ↓reduceDIte]
    rw [← liftedRightConeIsoNat_base]
    change (incl ≫ liftedRightConeIsoNat.{u}.hom) ≫ liftedRightConeIsoNat.{u}.inv ≫ fill.l =
      (incl ≫ liftedRightConeIsoNat.{u}.hom) ≫ p
    rw [Category.assoc, Iso.hom_inv_id_assoc, h1]
    rfl
  have hc_apex : simplicialRightConePoint.app K ≫ c = SSet.const I := by
    have h2 : (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B) ≫ fill.l =
        (SSet.const I : (Δ[0] : SSet.{u + 1}) ⟶ X) := by
      have hsub : Subcomplex.lift (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B)
          (by rintro d _ ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩) ≫ A.ι =
          (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B) := Subcomplex.lift_ι _ _
      rw [← hsub, Category.assoc, fill.fac_left]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have hx2 : (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B).app d x ∈ S₂.obj d := ⟨x, rfl⟩
      have hx1 : (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B).app d x ∉ S₁.obj d :=
        fun h1 ↦ hDisj _ h1 hx2
      change (if h : (SSet.const apexV : (Δ[0] : SSet.{u + 1}) ⟶ B).app d x ∈ S₁.obj d then _
        else (SSet.const I : B ⟶ X).app d _) =
        (SSet.const I : (Δ[0] : SSet.{u + 1}) ⟶ X).app d x
      simp only [hx1, ↓reduceDIte]
      rfl
    rw [← liftedRightConeIsoNat_apex]
    change (SSet.const apexV ≫ liftedRightConeIsoNat.{u}.hom) ≫
      liftedRightConeIsoNat.{u}.inv ≫ fill.l = SSet.const I
    rw [Category.assoc, Iso.hom_inv_id_assoc, h2]
  let base : K ⟶ X := simplicialRightConeDiagram.app K ≫ p
  let vp : (simplicialUndercategory base) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv base).symm ⟨p, rfl⟩
  let vc : (simplicialUndercategory base) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv base).symm ⟨c, hc_base⟩
  have hvp_init : IsInitial (simplicialUndercategory base) vp :=
    (isInfinityColimit_iff_isColimitDiagram base vp).2 (by
      simpa only [vp, Equiv.apply_symm_apply] using hp)
  obtain ⟨e, he1, he0⟩ := hvp_init.exists_hom vc
  let eUnder : Edge vp vc := Edge.mk e he1 he0
  let eApex := eUnder.map (simplicialUndercategoryProjection base)
  have hunder_proj (v : (simplicialUndercategory base) _⦋0⦌) :
      (simplicialUndercategoryProjection base).app (op ⦋0⦌) v =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
          (simplicialUndercategoryVertexEquiv base v).val) := by
    have hv : (simplicialUndercategoryHomEquiv base Δ[0] (SSet.yonedaEquiv.symm v)).val =
        (simplicialUndercategoryVertexEquiv base v).val := by
      apply congrArg Subtype.val
      apply (simplicialUndercategoryVertexEquiv base).symm.injective
      rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hproj : simplicialJoinInr K Δ[0] ≫ (simplicialUndercategoryVertexEquiv base v).val =
        SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection base).app (op ⦋0⦌) v) := by
      rw [← hv, ← simplicialUndercategoryProjection_homEquiv]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 := congrArg SSet.yonedaEquiv hproj
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hsrc : (simplicialUndercategoryProjection base).app (op ⦋0⦌) vp =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ p) := by
    rw [hunder_proj vp]
    simp only [vp, Equiv.apply_symm_apply]
  have htgt : (simplicialUndercategoryProjection base).app (op ⦋0⦌) vc = I := by
    rw [hunder_proj vc]
    simp only [vc, Equiv.apply_symm_apply, hc_apex, SSet.yonedaEquiv_const]
  have hhom : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ p)) ⟶
      HomotopyCategory.mk I :=
    eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫ homMk eApex ≫
      eqToHom (congrArg HomotopyCategory.mk htgt)
  exact isInitial_of_hom_to_isInitial hX hI hhom

end InitialColimits

/-! ### Section 2: Discrete spaces, prefix colimit, characteristic map, and tail germs -/

section DiscreteSpacesData

private abbrev natKan : KanCat.{u} := discreteKan (ULift.{u} ℕ)
private abbrev prefixKan (n : ℕ) : KanCat.{u} := discreteKan (ULift.{u} {k : ℕ // k < n})
private abbrev tailKan (n : ℕ) : KanCat.{u} := discreteKan (Tail.{u} n)
private abbrev boolKan : KanCat.{u} := discreteKan (ULift.{u} Bool)

private def discreteKanMap {α β : Type u} (g : α → β) :
    (discreteKan α).obj ⟶ (discreteKan β).obj :=
  (SimplicialObject.const (Type u)).map (↾g)

private def prefixIncl (n : ℕ) : (prefixKan.{u} n).obj ⟶ natKan.{u}.obj :=
  discreteKanMap fun k ↦ ULift.up k.down.val

private def prefixTrans {m n : ℕ} (h : m ≤ n) : (prefixKan.{u} m).obj ⟶ (prefixKan.{u} n).obj :=
  discreteKanMap fun k ↦ ULift.up ⟨k.down.val, lt_of_lt_of_le k.down.2 h⟩

private def tailToNat (n : ℕ) : (tailKan.{u} n).obj ⟶ natKan.{u}.obj :=
  discreteKanMap fun k ↦ ULift.up k.down.val

private def charMap (n : ℕ) : natKan.{u}.obj ⟶ boolKan.{u}.obj :=
  discreteKanMap fun k ↦ ULift.up (decide (n ≤ k.down))

private def toOnePoint (Y : SSet.{u}) : Y ⟶ onePointSpace.{u}.obj :=
  (Functor.isTerminalConst _ Types.isTerminalPUnit).from Y

private abbrev boolFalse : onePointSpace.{u}.obj ⟶ boolKan.{u}.obj :=
  discreteKanPoint (ULift.up.{u} false)

private abbrev boolTrue : onePointSpace.{u}.obj ⟶ boolKan.{u}.obj :=
  discreteKanPoint (ULift.up.{u} true)

private theorem prefixIncl_comp_charMap (n : ℕ) :
    prefixIncl.{u} n ≫ charMap.{u} n = toOnePoint (prefixKan.{u} n).obj ≫ boolFalse.{u} := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
  change ULift.up (decide (n ≤ k.down.val)) = ULift.up false
  congr 1
  exact decide_eq_false (Nat.not_le.2 k.down.2)

private theorem tailToNat_comp_charMap (n : ℕ) :
    tailToNat.{u} n ≫ charMap.{u} n = toOnePoint (tailKan.{u} n).obj ≫ boolTrue.{u} := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
  change ULift.up (decide (n ≤ k.down.val)) = ULift.up true
  congr 1
  exact decide_eq_true k.down.2

private def emptyBoolSquare : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} :=
  strictKanSquareNerve
    (discreteFiberToPoint boolFalse.{u} (ULift.up true))
    (discreteFiber boolFalse.{u} (ULift.up true)).ι
    boolTrue.{u}
    boolFalse.{u}
    (isPullback_discreteFiber boolFalse.{u} (ULift.up true)).w

private theorem isPullbackSquare_emptyBoolSquare : IsPullbackSquare emptyBoolSquare.{u} :=
  isPullbackSquare_discreteFiber boolFalse.{u} (ULift.up true)

private theorem isInitial_emptyBoolFiber :
    IsInitial spaces.{u}
      (spaces.ofKan (KanCat.of (discreteFiber boolFalse.{u} (ULift.up true)))) := by
  refine (isInitial_spaces_iff_isEmpty _).2 ⟨fun x ↦ ?_⟩
  have hx : (ULift.up false : ULift.{u} Bool) = ULift.up true := x.2
  have : false = true := congrArg ULift.down hx
  cases this

private def prefixDiagram : ULift.{u} ℕ ⥤ SSet.{u} where
  obj n := (prefixKan.{u} n.down).obj
  map {_ _} f := prefixTrans (ULift.up_le.1 (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

private def prefixCocone : Cocone prefixDiagram.{u} where
  pt := natKan.{u}.obj
  ι :=
    { app := fun n ↦ prefixIncl n.down
      naturality := fun _ _ _ ↦ rfl }

private def isColimit_prefixCocone : IsColimit prefixCocone.{u} where
  desc s :=
    { app d := ↾fun k : ULift.{u} ℕ ↦
        (s.ι.app (ULift.up (k.down + 1))).app d (ULift.up ⟨k.down, Nat.lt_succ_self k.down⟩)
      naturality {d e} θ := ConcreteCategory.hom_ext _ _ fun k ↦
        congrArg (fun φ : (prefixKan.{u} (k.down + 1)).obj.obj d ⟶ s.pt.obj e ↦
            φ (ULift.up ⟨k.down, Nat.lt_succ_self k.down⟩))
          ((s.ι.app (ULift.up (k.down + 1))).naturality θ) }
  fac s n := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
    have hle : ULift.up (k.down.val + 1) ≤ n := ULift.up_le.2 k.down.2
    have hw := congrArg (fun φ : (prefixKan.{u} (k.down.val + 1)).obj.obj d ⟶ s.pt.obj d ↦
        φ (ULift.up ⟨k.down.val, Nat.lt_succ_self k.down.val⟩))
      (congr_app (s.w (homOfLE hle)) d)
    exact hw.symm
  uniq s m hm := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro k
    exact congrArg (fun φ : (prefixKan.{u} (k.down + 1)).obj.obj d ⟶ s.pt.obj d ↦
        φ (ULift.up ⟨k.down, Nat.lt_succ_self k.down⟩))
      (congr_app (hm (ULift.up (k.down + 1))) d)

private def prefixCoconeNerve :
    simplicialRightCone (UL.{u}.obj (nerve (ULift.{u} ℕ))) ⟶ spaces.{u} :=
  strictKanCoconeNerve prefixCocone.{u}
    (fun n ↦ (prefixKan.{u} n.down).property) natKan.{u}.property

private theorem isColimitDiagram_prefixCoconeNerve : IsColimitDiagram prefixCoconeNerve.{u} := by
  refine isColimitDiagram_strictKanCoconeNerve_of_geometric prefixCocone.{u}
    (fun n ↦ (prefixKan.{u} n.down).property) natKan.{u}.property ?_
  have : IsIso (Limits.colimit.desc prefixDiagram.{u} prefixCocone.{u}) := by
    have hEq : Limits.colimit.desc prefixDiagram.{u} prefixCocone.{u} =
        (colimit.isoColimitCocone ⟨prefixCocone.{u}, isColimit_prefixCocone.{u}⟩).hom := rfl
    rw [hEq]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_isIso _

private abbrev raisedNerveVertex {C : Type u} [SmallCategory C] (a : C) :
    (UL.{u}.obj (nerve C)) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ a)

private theorem prefixCoconeNerve_apex :
    SSet.yonedaEquiv (simplicialRightConePoint.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
        prefixCoconeNerve.{u}) =
      spaces.ofKan natKan.{u} := by
  rw [prefixCoconeNerve, strictKanCoconeNerve, ← liftedRightConeIsoNat_apex, Category.assoc,
    Iso.hom_inv_id_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
  exact spaces.vertexEquiv.injective rfl

private theorem prefixCoconeNerve_leg (n : ℕ) :
    rightConeLeg (raisedNerveVertex (ULift.up.{u} n)) ≫ prefixCoconeNerve.{u} =
      SSet.yonedaEquiv.symm (spacesEdge (prefixIncl.{u} n)).edge := by
  let a : ULift.{u} ℕ := ULift.up n
  let k0 : (UL.{u}.obj (nerve (ULift.{u} ℕ))) _⦋0⦌ := raisedNerveVertex a
  let s : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone (ULift.{u} ℕ)) 1) :=
    SSet.yonedaEquiv (rightConeLeg k0 ≫ liftedRightConeIsoNat.{u}.inv)
  have h₀ : s.down.obj 0 = Join.left a := by
    have h : (UL.{u}.obj (nerve (OrdinaryRightCone (ULift.{u} ℕ)))).δ 1 s =
        raisedNerveVertex (Join.left a) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        rightConeLeg_δ_one (K := UL.{u}.obj (nerve (ULift.{u} ℕ))) k0,
        ← liftedRightConeIsoNat_base, Category.assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    exact congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone (ULift.{u} ℕ)) 0) ↦
      z.down.obj 0) h
  have h₁ : s.down.obj 1 = OrdinaryRightCone.apex (ULift.{u} ℕ) := by
    have h : (UL.{u}.obj (nerve (OrdinaryRightCone (ULift.{u} ℕ)))).δ 0 s =
        raisedNerveVertex (OrdinaryRightCone.apex (ULift.{u} ℕ)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        rightConeLeg_δ_zero (K := UL.{u}.obj (nerve (ULift.{u} ℕ))) k0,
        ← liftedRightConeIsoNat_apex, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, SSet.yonedaEquiv_const]
    exact congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone (ULift.{u} ℕ)) 0) ↦
      z.down.obj 0) h
  let f : Join.left a ⟶ OrdinaryRightCone.apex (ULift.{u} ℕ) := Join.edge a (ULift.up 0)
  have hs : s.down = ComposableArrows.mk₁ f :=
    ComposableArrows.ext₁ h₀ h₁ (by
      rw [← cancel_mono (eqToHom h₁)]
      exact (OrdinaryRightCone.apexIsTerminal (ULift.{u} ℕ)).hom_ext _ _)
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, prefixCoconeNerve, strictKanCoconeNerve, ← Category.assoc,
    SSet.yonedaEquiv_comp, spacesEdge_edge_eq_ordinaryToSimplicialNerve]
  change (strictKanDiagramNerve (coconeExtendToRightCone prefixCocone.{u})
    (coconeExtendToRightCone_kanComplex prefixCocone.{u}
      (fun n ↦ (prefixKan.{u} n.down).property) natKan.{u}.property)).app (op ⦋1⦌) s = _
  rw [show s = ULift.up (ComposableArrows.mk₁ f) from ULift.ext hs]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  refine congrArg _ ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

private def diagGermVertex : (tailGermKan natKan.{u}).obj _⦋0⦌ :=
  Quotient.mk (tailGermSetoid (ULift.{u} ℕ)) (fun k ↦ ULift.up k)

private def tailGermSelfVertex (n : ℕ) : (tailGermKan (tailKan.{u} n)).obj _⦋0⦌ :=
  Quotient.mk (tailGermSetoid (Tail.{u} n)) (fun k ↦ ULift.up ⟨max n k, le_max_left n k⟩)

private def tailGermPoint {α : Type u} (q : (tailGermKan (discreteKan α)).obj _⦋0⦌) :
    onePointSpace.{u}.obj ⟶ (tailGermKan (discreteKan α)).obj where
  app _ := ↾fun _ ↦ q
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := tailGermSetoid α) q
    exact Quotient.sound (s := tailGermSetoid α) ⟨0, fun _ _ ↦ rfl⟩

private def tailGermMap {X Y : KanCat.{u}} (g : X.obj ⟶ Y.obj) :
    (tailGermKan X).obj ⟶ (tailGermKan Y).obj :=
  ((underlyingFunctor tailGermEnriched.{u}).map (ObjectProperty.homMk g)).hom

private theorem uncurry_eHomEquiv_kanCat {X Y : KanCat.{u}} (f : X ⟶ Y) :
    uncurry (A := X.obj) (eHomEquiv SSet.{u} f) = (ρ_ X.obj).hom ≫ f.hom := by
  change uncurry (A := X.obj) (curry ((ρ_ X.obj).hom ≫ f.hom)) = _
  exact uncurry_curry _

private theorem tailGermMap_app {X Y : KanCat.{u}} (g : X.obj ⟶ Y.obj)
    (d : SimplexCategoryᵒᵖ) (f : ℕ → X.obj.obj d) :
    (tailGermMap g).app d (Quotient.mk (tailGermSetoid (X.obj.obj d)) f) =
      Quotient.mk (tailGermSetoid (Y.obj.obj d)) (fun k ↦ g.app d (f k)) := by
  have h := eHomEquiv_underlyingFunctor_map tailGermEnriched.{u} (ObjectProperty.homMk g : X ⟶ Y)
  have h1 : (ρ_ (tailGermKan X).obj).hom ≫ tailGermMap g =
      ((tailGermKan X).obj ◁ eHomEquiv SSet.{u} (ObjectProperty.homMk g : X ⟶ Y)) ≫
        tailGermEvalMap X Y := by
    have h' := congrArg (uncurry (A := (tailGermKan X).obj)) h
    rw [uncurry_eHomEquiv_kanCat, uncurry_natural_left] at h'
    dsimp only [tailGermEnriched] at h'
    rw [uncurry_curry] at h'
    exact h'
  have h2 := ConcreteCategory.congr_hom (congr_app h1 d)
    ((Quotient.mk (tailGermSetoid (X.obj.obj d)) f, PUnit.unit) :
      ((tailGermKan X).obj ⊗ 𝟙_ SSet.{u}).obj d)
  change (tailGermMap g).app d (Quotient.mk (tailGermSetoid (X.obj.obj d)) f) =
      Quotient.mk (tailGermSetoid (Y.obj.obj d)) (fun k ↦
        ((ihom.ev X.obj).app Y.obj).app d
          (f k, (eHomEquiv SSet.{u} (ObjectProperty.homMk g : X ⟶ Y)).app d PUnit.unit)) at h2
  refine h2.trans (congrArg (Quotient.mk (tailGermSetoid (Y.obj.obj d))) (funext fun k ↦ ?_))
  have hg := uncurry_eHomEquiv_kanCat (ObjectProperty.homMk g : X ⟶ Y)
  exact ConcreteCategory.congr_hom (congr_app hg d)
    ((f k, PUnit.unit) : (X.obj ⊗ 𝟙_ SSet.{u}).obj d)

private theorem spacesEdge_map_tailGermSpaces {X Y : KanCat.{u}} (g : X.obj ⟶ Y.obj) :
    ((spacesEdge (X := X.obj) (Y := Y.obj) g).map tailGermSpaces.{u}).edge =
      (spacesEdge (X := (tailGermKan X).obj) (Y := (tailGermKan Y).obj) (tailGermMap g)).edge := by
  change tailGermSpaces.{u}.app (op ⦋1⦌) (spacesEdge g).edge = _
  rw [spacesEdge_edge_eq_ordinaryToSimplicialNerve, spacesEdge_edge_eq_ordinaryToSimplicialNerve]
  change (ordinaryToSimplicialNerve KanCat.{u} ≫ SimplicialNerve.map tailGermEnriched.{u}).app
    (op ⦋1⦌) (ComposableArrows.mk₁ (ObjectProperty.homMk g : X ⟶ Y)) = _
  rw [ordinaryToSimplicialNerve_comp_map]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  congr 1
  exact ComposableArrows.ext₁ rfl rfl (by
    change (underlyingFunctor tailGermEnriched.{u}).map (ObjectProperty.homMk g) =
      ObjectProperty.homMk (tailGermMap g)
    rfl)

private theorem tailGermPoint_comp_tailGermMap (n : ℕ) :
    tailGermPoint (tailGermSelfVertex.{u} n) ≫ tailGermMap (tailToNat.{u} n) =
      tailGermPoint diagGermVertex.{u} := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
  have h := tailGermMap_app (X := tailKan.{u} n) (Y := natKan.{u}) (tailToNat.{u} n) d
    (fun k ↦ ULift.up ⟨max n k, le_max_left n k⟩)
  change (tailGermMap (tailToNat.{u} n)).app d
      (Quotient.mk (tailGermSetoid ((tailKan.{u} n).obj.obj d))
        (fun k ↦ ULift.up ⟨max n k, le_max_left n k⟩)) = diagGermVertex.{u}
  rw [h]
  refine Quotient.sound (s := tailGermSetoid (ULift.{u} ℕ)) ⟨n, fun k hk ↦ ?_⟩
  change ULift.up (max n k) = ULift.up k
  congr 1
  exact max_eq_right hk

end DiscreteSpacesData

/-! ### Section 3: `tailGermSpaces` is not the shape of any ∞-topos -/

section NotShapeOfAnyTopos

private theorem homMk_spacesEdge_comp {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex]
    [C.KanComplex] (f : A ⟶ B) (g : B ⟶ C) :
    homMk (spacesEdge f) ≫ homMk (spacesEdge g) = homMk (spacesEdge (f ≫ g)) :=
  HomotopyCategory.homMk_comp_homMk (spacesEdgeCompStruct f g)

private theorem homMk_edge_eq {C : SSet.{u + 1}} {x y x' y' : C _⦋0⦌}
    (hx : x = x') (hy : y = y') {e : Edge x y} {e' : Edge x' y'} (he : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hy) = homMk e' := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext he)

private theorem isInitial_map_of_isLeftAdjoint {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R)
    {x : C _⦋0⦌} (hx : IsInitial C x) : IsInitial D (L.app (op ⦋0⦌) x) := by
  rw [isInitial_iff_isColimitDiagram_empty] at hx ⊢
  rw [← SSet.const_comp, ← Category.assoc]
  exact hAdj.isColimitDiagram_comp _ hx

private theorem uncurry_arrowVertexEquiv_symm_local {X : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    uncurry (SSet.const ((arrowVertexEquiv X).symm f) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
      fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫ f := by
  let e := stdSimplex.isTerminalObj₀.{u + 1}.uniqueUpToIso isTerminalTensorUnit
  have h1 : (SSet.const ((arrowVertexEquiv X).symm f) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
      e.hom ≫ (SSet.unitHomEquiv _).symm ((arrowVertexEquiv X).symm f) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hE : (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (e.inv ≫ SSet.const ((arrowVertexEquiv X).symm f)) =
        (arrowVertexEquiv X).symm f := rfl
    have := congrArg (e.hom ≫ ·) ((SSet.unitHomEquiv _).symm_apply_eq.2 hE.symm)
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp] at this
    exact congrArg SSet.yonedaEquiv this.symm
  rw [h1, uncurry_natural_left]
  dsimp only [arrowVertexEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  rw [Equiv.apply_symm_apply]
  change ((Δ[1] : SSet.{u + 1}) ◁ e.hom) ≫ uncurry (curry' f) = _
  have hU : uncurry (curry' f) = (ρ_ (Δ[1] : SSet.{u + 1})).hom ≫ f := by
    rw [← uncurry'_curry' f]
    exact (Iso.hom_inv_id_assoc (ρ_ (Δ[1] : SSet.{u + 1})) (uncurry (curry' f))).symm
  rw [hU, ← Category.assoc]
  congr 1

private theorem arrowVertex_endpoint {X : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ X) (i : Fin 2) :
    (SSet.const ((arrowVertexEquiv X).symm f) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) ≫ arrowEndpoint X i =
      SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  rw [← curry_uncurry (SSet.const _), curry_arrowEndpoint, uncurry_arrowVertexEquiv_symm_local,
    ← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]

private theorem homMk_spacesEdge_map_tailGermSpaces {X Y : KanCat.{u}} (g : X.obj ⟶ Y.obj) :
    eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex X).symm) ≫
        homMk ((spacesEdge (X := X.obj) (Y := Y.obj) g).map tailGermSpaces.{u}) ≫
        eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex Y)) =
      homMk (spacesEdge (X := (tailGermKan X).obj) (Y := (tailGermKan Y).obj)
        (tailGermMap g)) :=
  homMk_edge_eq (tailGermSpaces_vertex X) (tailGermSpaces_vertex Y)
    (spacesEdge_map_tailGermSpaces g)

private theorem exists_tailFactoring_globalSection {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hHom : AreHomotopic tailGermSpaces.{u} (q.inverseImage ≫ q.pushforward)) :
    let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
    ∃ tEdge : Edge (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}))
        (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan natKan.{u})),
      ∀ n : ℕ, ∃ tTail :
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) ⟶
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan (tailKan.{u} n))),
        tTail ≫ (mapHomotopyCategory q.inverseImage).map (homMk (spacesEdge (tailToNat.{u} n))) =
          homMk tEdge := by
  let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
  let Δ : spaces.{u} ⟶ X := q.inverseImage
  let Γ : X ⟶ spaces.{u} := q.pushforward
  obtain ⟨H, _⟩ := hHom.exists_homotopy
  obtain ⟨adj⟩ := q.adjunction.nonempty_adjunction
  let oneV : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}
  let natV : spaces.{u} _⦋0⦌ := spaces.ofKan natKan.{u}
  let tailV (n : ℕ) : spaces.{u} _⦋0⦌ := spaces.ofKan (tailKan.{u} n)
  let ptNat : HomotopyCategory.mk oneV ⟶ HomotopyCategory.mk ((Δ ≫ Γ).app (op ⦋0⦌) natV) :=
    homMk (spacesEdge (tailGermPoint diagGermVertex.{u})) ≫
      eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex natKan.{u}).symm) ≫
      homMk (homEdge H natV)
  let ptTail (n : ℕ) :
      HomotopyCategory.mk oneV ⟶ HomotopyCategory.mk ((Δ ≫ Γ).app (op ⦋0⦌) (tailV n)) :=
    homMk (spacesEdge (tailGermPoint (tailGermSelfVertex.{u} n))) ≫
      eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex (tailKan.{u} n)).symm) ≫
      homMk (homEdge H (tailV n))
  have hpt_fac (n : ℕ) :
      ptTail n ≫ (mapHomotopyCategory (Δ ≫ Γ)).map (homMk (spacesEdge (tailToNat.{u} n))) =
        ptNat := by
    change (homMk (spacesEdge (tailGermPoint (tailGermSelfVertex.{u} n))) ≫
        eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex (tailKan.{u} n)).symm) ≫
        homMk (homEdge H (tailV n))) ≫
        homMk ((spacesEdge (tailToNat.{u} n)).map (Δ ≫ Γ)) = _
    rw [Category.assoc, Category.assoc, ← homEdge_naturality H (spacesEdge (tailToNat.{u} n)),
      ← Category.assoc (eqToHom _)]
    have hcomp := homMk_spacesEdge_map_tailGermSpaces (tailToNat.{u} n)
    have hstep : eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex (tailKan.{u} n)).symm) ≫
        homMk ((spacesEdge (tailToNat.{u} n)).map tailGermSpaces.{u}) =
        homMk (spacesEdge (tailGermMap (tailToNat.{u} n))) ≫
        eqToHom (congrArg HomotopyCategory.mk (tailGermSpaces_vertex natKan.{u}).symm) := by
      rw [← hcomp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hstep, ← Category.assoc, ← Category.assoc, homMk_spacesEdge_comp,
      tailGermPoint_comp_tailGermMap n, Category.assoc]
  let t : HomotopyCategory.mk (Δ.app (op ⦋0⦌) oneV) ⟶
      HomotopyCategory.mk (Δ.app (op ⦋0⦌) natV) :=
    (adj.homEquiv (HomotopyCategory.mk oneV) (HomotopyCategory.mk (Δ.app (op ⦋0⦌) natV))).symm
      ptNat
  let tTail (n : ℕ) : HomotopyCategory.mk (Δ.app (op ⦋0⦌) oneV) ⟶
      HomotopyCategory.mk (Δ.app (op ⦋0⦌) (tailV n)) :=
    (adj.homEquiv (HomotopyCategory.mk oneV) (HomotopyCategory.mk (Δ.app (op ⦋0⦌) (tailV n)))).symm
      (ptTail n)
  obtain ⟨tEdge0, htEdge0⟩ := exists_edge_of_homotopyCategory_hom t
  refine ⟨Edge.mk tEdge0.edge tEdge0.src_eq tEdge0.tgt_eq, fun n ↦ ⟨tTail n, ?_⟩⟩
  change tTail n ≫ (mapHomotopyCategory Δ).map (homMk (spacesEdge (tailToNat.{u} n))) =
    homMk tEdge0
  rw [htEdge0]
  dsimp only [t, tTail]
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  exact hpt_fac n

private theorem isInitial_of_bool_equalizer {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (w : X _⦋0⦌)
    (φ ψ : let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
      HomotopyCategory.mk w ⟶
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})))
    (hφψ : let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
      φ ≫ homMk ((spacesEdge boolTrue.{u}).map q.inverseImage) =
        ψ ≫ homMk ((spacesEdge boolFalse.{u}).map q.inverseImage)) :
    IsInitial X w := by
  let hX : IsInfinityTopos.{u, u + 1} X := q.sourceTopos
  let : X.Quasicategory := hX.quasicategory_ambient
  let Δ : spaces.{u} ⟶ X := q.inverseImage
  let emptyFiber : KanCat.{u} := KanCat.of (discreteFiber boolFalse.{u} (ULift.up true))
  have hEmptyFiberInit : IsInitial X (Δ.app (op ⦋0⦌) (spaces.ofKan emptyFiber)) :=
    isInitial_map_of_isLeftAdjoint q.adjunction isInitial_emptyBoolFiber
  have hEmptyPb : IsPullbackSquare (emptyBoolSquare.{u} ≫ Δ) :=
    q.leftExact.isPullbackSquare_comp emptyBoolSquare.{u} isPullbackSquare_emptyBoolSquare
  have hsq_edge (i₀ j₀ i₁ j₁ : Fin 2) (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁)
      (m : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
      (hm : SSet.yonedaEquiv m = squareTensorEdge i₀ j₀ i₁ j₁ hi hj) :
      m ≫ emptyBoolSquare.{u} ≫ Δ =
        SSet.yonedaEquiv.symm (Δ.app (op ⦋1⦌) (emptyBoolSquare.{u}.app (op ⦋1⦌)
          (squareTensorEdge i₀ j₀ i₁ j₁ hi hj))) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, hm]
  have hsq1 : SSet.yonedaEquiv.symm
        ((spacesEdge (discreteFiberToPoint boolFalse.{u} (ULift.up true))).map Δ).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ emptyBoolSquare.{u} ≫ Δ := by
    rw [hsq_edge 0 0 1 0 (by decide) (by decide) _
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)]
    congr 1
    exact congrArg (Δ.app (op ⦋1⦌))
      (strictKanSquareNerve_edge₁_eq_spacesEdge
        (discreteFiberToPoint boolFalse.{u} (ULift.up true))
        (discreteFiber boolFalse.{u} (ULift.up true)).ι
        boolTrue.{u} boolFalse.{u}
        (isPullback_discreteFiber boolFalse.{u} (ULift.up true)).w).symm
  have hsq2 : SSet.yonedaEquiv.symm
        ((spacesEdge (discreteFiber boolFalse.{u} (ULift.up true)).ι).map Δ).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ emptyBoolSquare.{u} ≫ Δ := by
    rw [hsq_edge 0 0 0 1 (by decide) (by decide) _
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)]
    congr 1
    exact congrArg (Δ.app (op ⦋1⦌))
      (strictKanSquareNerve_edge₂_eq_spacesEdge
        (discreteFiberToPoint boolFalse.{u} (ULift.up true))
        (discreteFiber boolFalse.{u} (ULift.up true)).ι
        boolTrue.{u} boolFalse.{u}
        (isPullback_discreteFiber boolFalse.{u} (ULift.up true)).w).symm
  have hsq3 : SSet.yonedaEquiv.symm ((spacesEdge boolTrue.{u}).map Δ).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ emptyBoolSquare.{u} ≫ Δ := by
    rw [hsq_edge 1 0 1 1 (by decide) (by decide) _
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)]
    congr 1
    exact congrArg (Δ.app (op ⦋1⦌))
      (strictKanSquareNerve_edge₃_eq_spacesEdge
        (discreteFiberToPoint boolFalse.{u} (ULift.up true))
        (discreteFiber boolFalse.{u} (ULift.up true)).ι
        boolTrue.{u} boolFalse.{u}
        (isPullback_discreteFiber boolFalse.{u} (ULift.up true)).w).symm
  have hsq4 : SSet.yonedaEquiv.symm ((spacesEdge boolFalse.{u}).map Δ).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ emptyBoolSquare.{u} ≫ Δ := by
    rw [hsq_edge 0 1 1 1 (by decide) (by decide) _
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)]
    congr 1
    exact congrArg (Δ.app (op ⦋1⦌))
      (strictKanSquareNerve_edge₄_eq_spacesEdge
        (discreteFiberToPoint boolFalse.{u} (ULift.up true))
        (discreteFiber boolFalse.{u} (ULift.up true)).ι
        boolTrue.{u} boolFalse.{u}
        (isPullback_discreteFiber boolFalse.{u} (ULift.up true)).w).symm
  obtain ⟨χ, -, -⟩ := hEmptyPb.exists_hom hsq1 hsq2 hsq3 hsq4 φ ψ hφψ
  exact isInitial_of_hom_to_isInitial hX hEmptyFiberInit χ

private theorem pullback_vertex_isInitial_of_tailFactoring {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (tEdge : Edge (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}))
      (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan natKan.{u})))
    (ht_fac : let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
      ∀ n : ℕ, ∃ tTail :
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) ⟶
        HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan (tailKan.{u} n))),
        tTail ≫ (mapHomotopyCategory q.inverseImage).map (homMk (spacesEdge (tailToNat.{u} n))) =
          homMk tEdge)
    (β : simplicialRightCone (UL.{u}.obj (nerve (ULift.{u} ℕ))) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβ1 : β ≫ arrowEndpoint X 1 = prefixCoconeNerve.{u} ≫ q.inverseImage)
    (hβApex : simplicialRightConePoint.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫ β =
      SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm tEdge.edge)))
    (k : (UL.{u}.obj (nerve (ULift.{u} ℕ))) _⦋0⦌) :
    IsInitial X ((simplicialRightConeDiagram.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
      (β ≫ arrowEndpoint X 0)).app (op ⦋0⦌) k) := by
  let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
  let Δ : spaces.{u} ⟶ X := q.inverseImage
  let pCone : simplicialRightCone (UL.{u}.obj (nerve (ULift.{u} ℕ))) ⟶ X :=
    β ≫ arrowEndpoint X 0
  let n : ℕ := (k.down.obj 0).down
  have hk_eq : k = raisedNerveVertex (ULift.up.{u} n) := by
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun i ↦ by rw [Fin.eq_zero i]; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [hk_eq]
  let k0 := raisedNerveVertex (ULift.up.{u} n)
  let F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    rightConeLeg k0 ≫ β
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := uncurry F
  let eLeft : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s
  let eTop : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s
  let eBot : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s
  let eRight : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s
  have heTop : eTop = rightConeLeg k0 ≫ pCone := by
    have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint 0 s
    rw [curry_uncurry] at h
    exact h.symm
  have heBot : eBot = SSet.yonedaEquiv.symm ((spacesEdge (prefixIncl.{u} n)).map Δ).edge := by
    have h1 : eBot = rightConeLeg k0 ≫ (prefixCoconeNerve.{u} ≫ Δ) := by
      have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 s
      rw [curry_uncurry] at h
      refine h.symm.trans ?_
      change (rightConeLeg k0 ≫ β) ≫ arrowEndpoint X 1 = _
      rw [Category.assoc, hβ1]
    rw [h1]
    change (rightConeLeg k0 ≫ prefixCoconeNerve.{u}) ≫ Δ = _
    rw [prefixCoconeNerve_leg n, SSet.yonedaEquiv_symm_comp]
    rfl
  have heRight : eRight = SSet.yonedaEquiv.symm tEdge.edge := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ F =
        (SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm tEdge.edge)) :
          (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) := by
      rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc,
        rightConeLeg_δ_zero (K := UL.{u}.obj (nerve (ULift.{u} ℕ))) k0]
      exact hβApex
    have h2 : lift (𝟙 (Δ[1] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ≫
          ((Δ[1] : SSet.{u + 1}) ◁
            (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    dsimp only [eRight, s]
    rw [h2, Category.assoc, ← uncurry_natural_left, h1, uncurry_arrowVertexEquiv_symm_local,
      ← Category.assoc, lift_fst, Category.id_comp]
  have hwSrc : X.δ 1 (SSet.yonedaEquiv eLeft) =
      (simplicialRightConeDiagram.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
        pCone).app (op ⦋0⦌) k0 := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
    have hcorner : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        eLeft =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ eTop := by
      dsimp only [eLeft, eTop]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
    rw [hcorner, heTop, ← stdSimplex.δ_one_eq_const, ← Category.assoc,
      rightConeLeg_δ_one (K := UL.{u}.obj (nerve (ULift.{u} ℕ))) k0,
      Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have hwLeftTgt : X.δ 0 (SSet.yonedaEquiv eLeft) = Δ.app (op ⦋0⦌) (spaces.ofKan (prefixKan.{u} n)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
    have hcorner : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        eLeft =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ eBot := by
      dsimp only [eLeft, eBot]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
    rw [hcorner, heBot, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, ((spacesEdge (prefixIncl.{u} n)).map Δ).src_eq]
  have hwTopSrc : X.δ 1 (SSet.yonedaEquiv eTop) = X.δ 1 (SSet.yonedaEquiv eLeft) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.δ_one_eq_const]
    refine congrArg SSet.yonedaEquiv ?_
    dsimp only [eLeft, eTop]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
  have hwTopTgt : X.δ 0 (SSet.yonedaEquiv eTop) = Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
    have hcorner : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        eTop =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ eRight := by
      dsimp only [eTop, eRight]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ s) (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const])
    rw [hcorner, heRight, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact tEdge.src_eq
  let wToPref : Edge ((simplicialRightConeDiagram.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
        pCone).app (op ⦋0⦌) k0)
      (Δ.app (op ⦋0⦌) (spaces.ofKan (prefixKan.{u} n))) :=
    Edge.mk (SSet.yonedaEquiv eLeft) hwSrc hwLeftTgt
  let wToOne : Edge ((simplicialRightConeDiagram.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
        pCone).app (op ⦋0⦌) k0)
      (Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) :=
    Edge.mk (SSet.yonedaEquiv eTop) (hwTopSrc.trans hwSrc) hwTopTgt
  have hsqComm : homMk wToPref ≫ homMk ((spacesEdge (prefixIncl.{u} n)).map Δ) =
      homMk wToOne ≫ homMk tEdge :=
    homMk_comp_eq_of_square (s := s)
      (Equiv.symm_apply_apply SSet.yonedaEquiv eLeft)
      (Equiv.symm_apply_apply SSet.yonedaEquiv eTop)
      heBot.symm heRight.symm
  obtain ⟨tTailN, htTailN⟩ := ht_fac n
  let φ : HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ pCone).app (op ⦋0⦌) k0) ⟶
      HomotopyCategory.mk (Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) :=
    homMk wToOne ≫ tTailN ≫
      (mapHomotopyCategory Δ).map (homMk (spacesEdge (toOnePoint (tailKan.{u} n).obj)))
  let ψ : HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ pCone).app (op ⦋0⦌) k0) ⟶
      HomotopyCategory.mk (Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) :=
    homMk wToPref ≫
      (mapHomotopyCategory Δ).map (homMk (spacesEdge (toOnePoint (prefixKan.{u} n).obj)))
  have hφψ : φ ≫ homMk ((spacesEdge boolTrue.{u}).map Δ) =
      ψ ≫ homMk ((spacesEdge boolFalse.{u}).map Δ) := by
    have hL : φ ≫ homMk ((spacesEdge boolTrue.{u}).map Δ) =
        homMk wToOne ≫ homMk tEdge ≫ homMk ((spacesEdge (charMap.{u} n)).map Δ) := by
      dsimp only [φ]
      rw [Category.assoc, Category.assoc]
      have h1 : (mapHomotopyCategory Δ).map
            (homMk (spacesEdge (toOnePoint (tailKan.{u} n).obj))) ≫
            homMk ((spacesEdge boolTrue.{u}).map Δ) =
          (mapHomotopyCategory Δ).map
            (homMk (spacesEdge (tailToNat.{u} n))) ≫
            homMk ((spacesEdge (charMap.{u} n)).map Δ) := by
        rw [← mapHomotopyCategory_map_homMk Δ (spacesEdge boolTrue.{u}),
          ← mapHomotopyCategory_map_homMk Δ (spacesEdge (charMap.{u} n)),
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          homMk_spacesEdge_comp, homMk_spacesEdge_comp, tailToNat_comp_charMap n]
      rw [h1, ← Category.assoc tTailN, htTailN]
    have hR : ψ ≫ homMk ((spacesEdge boolFalse.{u}).map Δ) =
        homMk wToPref ≫ homMk ((spacesEdge (prefixIncl.{u} n)).map Δ) ≫
          homMk ((spacesEdge (charMap.{u} n)).map Δ) := by
      dsimp only [ψ]
      rw [Category.assoc]
      congr 1
      rw [← mapHomotopyCategory_map_homMk Δ (spacesEdge boolFalse.{u}),
        ← mapHomotopyCategory_map_homMk Δ (spacesEdge (prefixIncl.{u} n)),
        ← mapHomotopyCategory_map_homMk Δ (spacesEdge (charMap.{u} n)),
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        homMk_spacesEdge_comp, homMk_spacesEdge_comp, prefixIncl_comp_charMap n]
    calc φ ≫ homMk ((spacesEdge boolTrue.{u}).map Δ)
        = homMk wToOne ≫ homMk tEdge ≫ homMk ((spacesEdge (charMap.{u} n)).map Δ) := hL
      _ = (homMk wToOne ≫ homMk tEdge) ≫ homMk ((spacesEdge (charMap.{u} n)).map Δ) :=
          (Category.assoc _ _ _).symm
      _ = (homMk wToPref ≫ homMk ((spacesEdge (prefixIncl.{u} n)).map Δ)) ≫
            homMk ((spacesEdge (charMap.{u} n)).map Δ) :=
          congrArg (· ≫ _) hsqComm.symm
      _ = homMk wToPref ≫ homMk ((spacesEdge (prefixIncl.{u} n)).map Δ) ≫
            homMk ((spacesEdge (charMap.{u} n)).map Δ) :=
          Category.assoc _ _ _
      _ = ψ ≫ homMk ((spacesEdge boolFalse.{u}).map Δ) := hR.symm
  exact isInitial_of_bool_equalizer q _ φ ψ hφψ

private theorem false_of_isInitial_inverseImage_onePoint {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hHom : AreHomotopic tailGermSpaces.{u} (q.inverseImage ≫ q.pushforward))
    (hOneInit : IsInitial X (q.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}))) :
    False := by
  let : X.Quasicategory := q.sourceTopos.quasicategory_ambient
  obtain ⟨H, hHiso⟩ := hHom.exists_homotopy
  obtain ⟨adj⟩ := q.adjunction.nonempty_adjunction
  let oneV : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}
  obtain ⟨u, hu1, hu0⟩ := hOneInit.exists_hom (q.inverseImage.app (op ⦋0⦌) emptySpaceVertex.{u})
  let uEdge : Edge (q.inverseImage.app (op ⦋0⦌) oneV)
      (q.inverseImage.app (op ⦋0⦌) emptySpaceVertex.{u}) :=
    Edge.mk u hu1 hu0
  have hHemptyIso : IsIso (homMk (homEdge H emptySpaceVertex.{u})) := hHiso emptySpaceVertex.{u}
  let v : HomotopyCategory.mk oneV ⟶
      HomotopyCategory.mk (tailGermSpaces.{u}.app (op ⦋0⦌) emptySpaceVertex.{u}) :=
    adj.homEquiv (HomotopyCategory.mk oneV)
      (HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) emptySpaceVertex.{u}))
      (homMk uEdge) ≫ inv (homMk (homEdge H emptySpaceVertex.{u}))
  obtain ⟨eEmpty, -⟩ := exists_edge_of_homotopyCategory_hom v
  let gEmpty : onePointSpace.{u}.obj ⟶ (spaces.vertexEquiv
      (tailGermSpaces.{u}.app (op ⦋0⦌) emptySpaceVertex.{u})).obj :=
    (spacesHom eEmpty).hom
  exact tailGermSpaces_empty_isEmpty.false (gEmpty.app (op ⦋0⦌) PUnit.unit)

/-- **Main obstruction (`@Yonoha`'s proof route, Hub `#3913#issuecomment-8171997097`).**
For every ∞-topos `X : SSet.{u + 1}` and geometric morphism `q : GeometricMorphism.{u, u + 1} X spaces.{u}`,
the tail-germ Pro-space `tailGermSpaces.{u}` is NOT homotopic to `q.inverseImage ≫ q.pushforward`. -/
theorem not_areHomotopic_tailGermSpaces_shapeFunctor {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    ¬ AreHomotopic tailGermSpaces.{u} (q.inverseImage ≫ q.pushforward) := by
  intro hHom
  let hX : IsInfinityTopos.{u, u + 1} X := q.sourceTopos
  let : X.Quasicategory := hX.quasicategory_ambient
  let Δ : spaces.{u} ⟶ X := q.inverseImage
  obtain ⟨tEdge, ht_fac⟩ := exists_tailFactoring_globalSection q hHom
  let qCone : simplicialRightCone (UL.{u}.obj (nerve (ULift.{u} ℕ))) ⟶ X :=
    prefixCoconeNerve.{u} ≫ Δ
  have hqColim : IsColimitDiagram qCone :=
    q.adjunction.isColimitDiagram_comp prefixCoconeNerve.{u} isColimitDiagram_prefixCoconeNerve
  have hqApex : simplicialRightConePoint.app _ ≫ qCone =
      SSet.const (Δ.app (op ⦋0⦌) (spaces.ofKan natKan.{u})) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change SSet.yonedaEquiv ((simplicialRightConePoint.app _ ≫ prefixCoconeNerve.{u}) ≫ Δ) = _
    rw [SSet.yonedaEquiv_comp, prefixCoconeNerve_apex]
  let tArrow : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    SSet.const ((arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm tEdge.edge))
  have htArrow_tgt : tArrow ≫ arrowEndpoint X 1 = simplicialRightConePoint.app _ ≫ qCone := by
    rw [hqApex, arrowVertex_endpoint]
    congr 1
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact tEdge.tgt_eq
  have htArrow_src : tArrow ≫ arrowEndpoint X 0 =
      SSet.const (Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) := by
    rw [arrowVertex_endpoint]
    congr 1
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact tEdge.src_eq
  have : FunctorToTypes.Small.{u} (UL.{u}.obj (nerve (ULift.{u} ℕ))) := fun _ ↦
    small_of_injective (f := fun x : (UL.{u}.obj (nerve (ULift.{u} ℕ))).obj _ ↦ x.down)
      ULift.down_injective
  obtain ⟨β, _, hβ1, hβApex, hpColim⟩ :=
    hX.exists_isColimitDiagram_pullback (K := UL.{u}.obj (nerve (ULift.{u} ℕ)))
      hqColim tArrow htArrow_tgt
  have hAllInit := pullback_vertex_isInitial_of_tailFactoring q tEdge ht_fac β hβ1 hβApex
  have hEmptyFiberInit : IsInitial X
      (Δ.app (op ⦋0⦌) (spaces.ofKan (KanCat.of (discreteFiber boolFalse.{u} (ULift.up true))))) :=
    isInitial_map_of_isLeftAdjoint q.adjunction isInitial_emptyBoolFiber
  have hOneInit : IsInitial X (Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) := by
    have hpApex : SSet.yonedaEquiv
        (simplicialRightConePoint.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
          (β ≫ arrowEndpoint X 0)) =
        Δ.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}) := by
      have h1 : simplicialRightConePoint.app (UL.{u}.obj (nerve (ULift.{u} ℕ))) ≫
          (β ≫ arrowEndpoint X 0) = tArrow ≫ arrowEndpoint X 0 := by
        change (simplicialJoinInr (UL.{u}.obj (nerve (ULift.{u} ℕ))) Δ[0] ≫ β) ≫
          arrowEndpoint X 0 = _
        rw [hβApex]
      rw [h1, htArrow_src, SSet.yonedaEquiv_const]
    rw [← hpApex]
    exact isInitial_apex_of_isColimitDiagram_nat_of_forall_isInitial hX (β ≫ arrowEndpoint X 0)
      hpColim hAllInit hEmptyFiberInit
  exact false_of_isInitial_inverseImage_onePoint q hHom hOneInit

/-- `tailGermProVertex.{u}` is not isomorphic in `h(ToposShape.proSpaces.{u})` to `toposShape q`
for any ∞-topos `X` and geometric morphism `q : X ⟶ 𝒮`. -/
theorem not_nonempty_iso_toposShape_tailGermProVertex {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsEmpty (HomotopyCategory.mk (toposShape q) ≅ HomotopyCategory.mk tailGermProVertex.{u}) := by
  refine ⟨fun e ↦ not_areHomotopic_tailGermSpaces_shapeFunctor q ?_⟩
  exact (areHomotopic_iff_nonempty_iso _ _).2
    ((nonempty_proVertex_iso_iff isProSpace_tailGermSpaces_toposShape
      (isProSpace_shapeFunctor q)).1 ⟨e⟩)

/-- `ULift.up tailGermProVertex.{u}` is not isomorphic in `h(ToposShape.proSpacesLifted.{u})` to
`coherentShapeFunctor(𝒳)` for any ∞-topos vertex `𝒳 : rTop.{u}`. -/
theorem not_nonempty_iso_coherentShapeFunctor_tailGermProVertex
    (𝒳 : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsEmpty (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳) ≅
      HomotopyCategory.mk (ULift.up tailGermProVertex.{u})) := by
  refine ⟨fun e ↦ ?_⟩
  let q := overSpacesMorphism 𝒳
  have h1 : (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).obj
      (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳)) ≅
      HomotopyCategory.mk (toposShape q) :=
    coherentShapeFunctorHomotopyIso.{u}.app (HomotopyCategory.mk 𝒳)
  have h2 : (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).obj
      (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳)) ≅
      HomotopyCategory.mk tailGermProVertex.{u} :=
    (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).mapIso e
  exact (not_nonempty_iso_toposShape_tailGermProVertex q).false (h1.symm ≪≫ h2)

end NotShapeOfAnyTopos

/-! ### Section 4: Unconditional counit failure and positive representable contrast (HTT 7.1.6.16) -/

section CounitFailureAndContrast

/-- **Unconditional failure of the 7.1.6.15 shape counit at `tailGermProVertex` (any edge).**
At `X̂_tail = ULift.up tailGermProVertex.{u}`, no edge from `coherentShapeFunctor(𝒳)` to `X̂_tail`
is an isomorphism in `h(ToposShape.proSpacesLifted.{u})`, for any `𝒳 : rTop.{u}` — in particular
for `𝒳 = coherentLocalSystemsFunctor(X̂_tail)`. -/
theorem not_isIso_edge_to_tailGermProVertex (𝒳 : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (s : Edge (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳) (ULift.up tailGermProVertex.{u})) :
    ¬ IsIso (homMk s) := fun _ ↦
  (not_nonempty_iso_coherentShapeFunctor_tailGermProVertex 𝒳).false (asIso (homMk s))

/-- **Unconditional failure of the canonical counit of `coherentShapeFunctor ⊣ coherentLocalSystemsFunctor`
at `X̂_tail = ULift.up tailGermProVertex.{u}` (HTT Warning 7.1.6.16).** -/
theorem not_isIso_coherentLocalSystems_counit_tailGerm
    (ε : SSet.Homotopy (coherentLocalSystemsFunctor.{u} ≫ coherentShapeFunctor.{u})
      (𝟙 proSpacesLifted.{u})) :
    ¬ IsIso (homMk (homEdge ε (ULift.up tailGermProVertex.{u}))) :=
  not_isIso_edge_to_tailGermProVertex
    (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up tailGermProVertex.{u}))
    (homEdge ε (ULift.up tailGermProVertex.{u}))

/-- Purely categorical Yoneda helper: if `F ⊣ G`, `I` and `J` are fully faithful, `I ⋙ F ≅ J`,
and `J ⋙ G ≅ I`, then the counit `F(G(J y)) ⟶ J y` is an isomorphism for every `y`. -/
private theorem isIso_counit_app_of_fullyFaithful_squares
    {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    {I : 𝒞 ⥤ 𝒟} {J : 𝒞 ⥤ ℰ} (hI : I.FullyFaithful) (hJ : J.FullyFaithful)
    {F : 𝒟 ⥤ ℰ} {G : ℰ ⥤ 𝒟} (H : F ⊣ G)
    (α : I ⋙ F ≅ J) (β : J ⋙ G ≅ I) (y : 𝒞) :
    IsIso (H.counit.app (J.obj y)) := by
  let eObj (a : 𝒞) : (a ⟶ y) ≃ (a ⟶ y) :=
    (hI.homEquiv (X := a) (Y := y)).trans <|
      ((Iso.homCongr (Iso.refl _) (β.app y).symm).trans <|
        ((H.homEquiv (I.obj a) (J.obj y)).symm.trans <|
          ((Iso.homCongr (α.app a) (Iso.refl _)).trans
            (hJ.homEquiv (X := a) (Y := y)).symm)))
  have heObj_apply (a : 𝒞) (f : a ⟶ y) :
      J.map (eObj a f) =
        α.inv.app a ≫ F.map (I.map f ≫ β.inv.app y) ≫ H.counit.app (J.obj y) := by
    dsimp only [eObj, Equiv.trans_apply]
    rw [hJ.homEquiv_symm_apply, hJ.map_preimage]
    simp only [Iso.homCongr_apply, Iso.refl_inv, Iso.symm_hom, Category.id_comp, hI.homEquiv_apply]
    change (α.app a).inv ≫ (H.homEquiv (I.obj a) (J.obj y)).symm (I.map f ≫ (β.app y).inv) ≫
      𝟙 (J.obj y) = _
    rw [Category.comp_id, Adjunction.homEquiv_symm_apply]
    rfl
  have heObj_nat {a b : 𝒞} (u : b ⟶ a) (f : a ⟶ y) :
      eObj b (u ≫ f) = u ≫ eObj a f := by
    apply hJ.map_injective
    rw [heObj_apply, J.map_comp, heObj_apply, I.map_comp, Category.assoc, F.map_comp,
      Category.assoc, ← Category.assoc (α.inv.app b)]
    have hnat := α.inv.naturality u
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← hnat, Category.assoc]
  let g : y ⟶ y := eObj y (𝟙 y)
  let gInv : y ⟶ y := (eObj y).symm (𝟙 y)
  have hgInv_g : gInv ≫ g = 𝟙 y := by
    have h := heObj_nat gInv (𝟙 y)
    rw [Category.comp_id] at h
    exact h.symm.trans (Equiv.apply_symm_apply (eObj y) (𝟙 y))
  have hg_gInv : g ≫ gInv = 𝟙 y := by
    apply (eObj y).injective
    rw [heObj_nat g gInv, Equiv.apply_symm_apply (eObj y) (𝟙 y), Category.comp_id]
  have hGiso : IsIso g := ⟨gInv, hg_gInv, hgInv_g⟩
  have hJiso : IsIso (J.map g) := inferInstance
  change IsIso (J.map (eObj y (𝟙 y))) at hJiso
  rw [heObj_apply, I.map_id, Category.id_comp] at hJiso
  have hEq : H.counit.app (J.obj y) =
      (F.mapIso (β.app y)).hom ≫ α.hom.app y ≫
        (α.inv.app y ≫ F.map (β.inv.app y) ≫ H.counit.app (J.obj y)) := by
    simp only [Functor.mapIso_hom, Iso.hom_inv_id_app_assoc, ← F.map_comp_assoc]
    change H.counit.app (J.obj y) = F.map ((β.app y).hom ≫ (β.app y).inv) ≫ H.counit.app (J.obj y)
    rw [Iso.hom_inv_id, F.map_id, Category.id_comp]
  rw [hEq]
  infer_instance

/-- **Positive representable contrast on the mounted 7.1.6.15 adjunction counit.**
For every space `K : spaces.{u} _⦋0⦌`, every universal counit homotopy `ε` of
`coherentShapeFunctor ⊣ coherentLocalSystemsFunctor` has an invertible component at the
representable Pro-space `spacesToProSpacesLifted(ULift.up K)`. -/
theorem isIso_coherentLocalSystems_counit_representable
    (ε : SSet.Homotopy (coherentLocalSystemsFunctor.{u} ≫ coherentShapeFunctor.{u})
      (𝟙 proSpacesLifted.{u}))
    (hε : ∀ p : proSpacesLifted.{u} _⦋0⦌,
      IsUniversalArrowTo (w := coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) p)
        coherentShapeFunctor.{u} (homEdge ε p))
    (K : spaces.{u} _⦋0⦌) :
    IsIso (homMk (homEdge ε (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)))) := by
  let : spacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let F := coherentShapeFunctor.{u}
  let G := coherentLocalSystemsFunctor.{u}
  let j := spacesToProSpacesLifted.{u}
  obtain ⟨ψ, hψ, _, _⟩ :=
    (coherentLocalSystems_printedAdjunction.{u}).2 tailGermSpaces.{u}
      isProSpace_tailGermSpaces_toposShape
  let i := (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_representableSliceFunctor hψ
  have hj : SimplicialMap.IsFullyFaithful j :=
    (isFullyFaithful_ulift_iff.{u + 1, u + 2} spacesToProSpaces.{u}).2
      spacesToProSpaces_isFullyFaithful
  obtain ⟨Hβ, hHβ⟩ :=
    (areHomotopic_coherentLocalSystems_representableSliceFunctor hψ).exists_homotopy
  have hObj (x : spacesLifted.{u} _⦋0⦌) :
      Nonempty (HomotopyCategory.mk ((i ≫ F).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (j.app (op ⦋0⦌) x)) := by
    obtain ⟨L⟩ := x
    obtain ⟨e⟩ := nonempty_iso_representableSliceFunctor_spaceSliceVertex hψ L
    obtain ⟨u⟩ := nonempty_coherentShapeFunctor_spaceSliceVertex_iso L
    exact ⟨(mapHomotopyCategory F).mapIso e ≪≫ u⟩
  obtain ⟨f, hf⟩ := exists_areHomotopic_comp_of_essentialImage hj (i ≫ F) fun x ↦ by
    obtain ⟨e⟩ := hObj x
    exact ⟨HomotopyCategory.mk x, ⟨e.symm⟩⟩
  have hAdj_fg : IsQuasicategoryLeftAdjoint f (𝟙 spacesLifted.{u}) :=
    isQuasicategoryLeftAdjoint_of_fullyFaithful hi hj
      isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems hf.symm
      (by
        simpa only [Category.id_comp] using
          (areHomotopic_coherentLocalSystems_representableSliceFunctor hψ))
  obtain ⟨Hfg⟩ := hAdj_fg.nonempty_adjunction
  have hIdEq : mapHomotopyCategory (𝟙 spacesLifted.{u}) = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) fun x y u ↦ ?_
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom u
    simp only [mapHomotopyCategory_map_homMk, Functor.id_map, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    exact congrArg homMk (Edge.ext rfl)
  let ef : mapHomotopyCategory f ≅ 𝟭 _ :=
    (Hfg.ofNatIsoRight (eqToIso hIdEq)).leftAdjointUniq Adjunction.id
  obtain ⟨Hfj, hHfj⟩ := hf.symm.exists_homotopy
  let α1 : mapHomotopyCategory i ⋙ mapHomotopyCategory F ≅
      mapHomotopyCategory f ⋙ mapHomotopyCategory j :=
    NatIso.ofComponents
      (fun x ↦
        have := hHfj (HomotopyCategory.objEquiv x)
        asIso (homMk (homEdge Hfj (HomotopyCategory.objEquiv x))))
      fun {x y} u ↦ by
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom u
        exact homEdge_naturality Hfj e
  let α : mapHomotopyCategory i ⋙ mapHomotopyCategory F ≅ mapHomotopyCategory j :=
    α1 ≪≫ CategoryTheory.Functor.isoWhiskerRight ef (mapHomotopyCategory j) ≪≫
      CategoryTheory.Functor.leftUnitor _
  let β : mapHomotopyCategory j ⋙ mapHomotopyCategory G ≅ mapHomotopyCategory i :=
    NatIso.ofComponents
      (fun x ↦
        have := hHβ (HomotopyCategory.objEquiv x)
        asIso (homMk (homEdge Hβ (HomotopyCategory.objEquiv x))))
      fun {x y} u ↦ by
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom u
        exact homEdge_naturality Hβ e
  obtain ⟨H⟩ :=
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.{u}.nonempty_adjunction
  have hCounitIso : IsIso (H.counit.app (HomotopyCategory.mk (j.app (op ⦋0⦌) (ULift.up K)))) :=
    isIso_counit_app_of_fullyFaithful_squares hi.ordinary.some hj.ordinary.some H α β
      (HomotopyCategory.mk (ULift.up K))
  let p : proSpacesLifted.{u} _⦋0⦌ := j.app (op ⦋0⦌) (ULift.up K)
  let epsHom : (mapHomotopyCategory F).obj (HomotopyCategory.mk (G.app (op ⦋0⦌) p)) ⟶
      HomotopyCategory.mk p := homMk (homEdge ε p)
  obtain ⟨cEdge, hcEdge⟩ := exists_edge_of_homotopyCategory_hom
    (H.counit.app (HomotopyCategory.mk p))
  obtain ⟨a, ha⟩ := (hε p).exists_edge cEdge
  let b : HomotopyCategory.mk (G.app (op ⦋0⦌) p) ⟶ HomotopyCategory.mk (G.app (op ⦋0⦌) p) :=
    H.homEquiv (HomotopyCategory.mk (G.app (op ⦋0⦌) p)) (HomotopyCategory.mk p) epsHom
  have hb : (mapHomotopyCategory F).map b ≫ H.counit.app (HomotopyCategory.mk p) = epsHom := by
    have h := H.homEquiv_counit (X := HomotopyCategory.mk (G.app (op ⦋0⦌) p))
      (Y := HomotopyCategory.mk p) b
    exact h.symm.trans (Equiv.symm_apply_apply _ _)
  obtain ⟨bEdge, hbEdge⟩ := exists_edge_of_homotopyCategory_hom b
  have hba_eq : (mapHomotopyCategory F).map (homMk bEdge ≫ homMk a) ≫ epsHom =
      (mapHomotopyCategory F).map (𝟙 _) ≫ epsHom := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    change (mapHomotopyCategory F).map (homMk bEdge) ≫
        (homMk (a.map F) ≫ homMk (homEdge ε p)) = _
    rw [ha, hcEdge, hbEdge, hb, CategoryTheory.Functor.map_id, Category.id_comp]
  obtain ⟨baEdge, hbaEdge⟩ := exists_edge_of_homotopyCategory_hom (homMk bEdge ≫ homMk a)
  have hba : homMk bEdge ≫ homMk a = 𝟙 _ := by
    rw [← hbaEdge, ← HomotopyCategory.homMk_id]
    apply (hε p).homMk_eq
    change (mapHomotopyCategory F).map (homMk baEdge) ≫ epsHom =
      (mapHomotopyCategory F).map (HomotopyCategory.homMk (Edge.id _)) ≫ epsHom
    rw [hbaEdge, HomotopyCategory.homMk_id]
    exact hba_eq
  have hab : homMk a ≫ homMk bEdge = 𝟙 _ := by
    apply (H.homEquiv (HomotopyCategory.mk (G.app (op ⦋0⦌) p)) (HomotopyCategory.mk p)).symm.injective
    rw [H.homEquiv_counit, H.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
      hbEdge, hb]
    change homMk (a.map F) ≫ homMk (homEdge ε p) =
      (mapHomotopyCategory F).map (𝟙 (HomotopyCategory.mk (G.app (op ⦋0⦌) p))) ≫
        H.counit.app (HomotopyCategory.mk p)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact ha.trans hcEdge
  have haIso : IsIso (homMk a) := ⟨homMk bEdge, hab, hba⟩
  have hFaIso : IsIso ((mapHomotopyCategory F).map (homMk a)) := inferInstance
  have hEq : epsHom =
      inv ((mapHomotopyCategory F).map (homMk a)) ≫ H.counit.app (HomotopyCategory.mk p) := by
    rw [← hcEdge, ← ha]
    change epsHom =
      inv ((mapHomotopyCategory F).map (homMk a)) ≫
        ((mapHomotopyCategory F).map (homMk a) ≫ epsHom)
    rw [IsIso.inv_hom_id_assoc]
  change IsIso epsHom
  rw [hEq]
  infer_instance

/-- **HTT Warning 7.1.6.16 (unconditional complete statement on the mounted 7.1.6.15 adjunction).**
1. `coherentShapeFunctor.{u} ⊣ coherentLocalSystemsFunctor.{u}` is the printed shape /
   local-systems adjunction of HTT Remark 7.1.6.15 (`coherentLocalSystems_printedAdjunction`).
2. Every universal counit homotopy `ε : coherentLocalSystemsFunctor ≫ coherentShapeFunctor ⟹ 𝟙`
   is an isomorphism at every representable Pro-space `spacesToProSpacesLifted(ULift.up K)`.
3. For the Pro-space `X̂_tail = ULift.up tailGermProVertex.{u}` (whose local-systems ∞-topos
   `𝒮_{/X̂_tail}` is equivalent to the printed `CofilteredRTopLimitCone` of
   `printedLocalSystemsDiagram tailGermSpaces ψ`), `X̂_tail` is not equivalent to `Sh(𝒳)` for ANY
   ∞-topos `𝒳`, and in particular the counit `Sh(𝒮_{/X̂_tail}) ⟶ X̂_tail` is NOT an equivalence in
   `h(ToposShape.proSpacesLifted.{u})`. -/
theorem htt_7_1_6_16 :
    IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} coherentLocalSystemsFunctor.{u} ∧
    (∃ ε : SSet.Homotopy (coherentLocalSystemsFunctor.{u} ≫ coherentShapeFunctor.{u})
        (𝟙 proSpacesLifted.{u}),
      (∀ p : proSpacesLifted.{u} _⦋0⦌,
        IsUniversalArrowTo (w := coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) p)
          coherentShapeFunctor.{u} (homEdge ε p)) ∧
      (∀ K : spaces.{u} _⦋0⦌,
        IsIso (homMk (homEdge ε (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K))))) ∧
      ¬ IsIso (homMk (homEdge ε (ULift.up tailGermProVertex.{u})))) ∧
    (∀ 𝒳 : (rTop.{u} : SSet.{u + 2}) _⦋0⦌,
      IsEmpty (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳) ≅
        HomotopyCategory.mk (ULift.up tailGermProVertex.{u}))) ∧
    (∃ (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
      (_ : ClassifiesCartesianFibration (targetEval spaces.{u})
        (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
      (L : CofilteredRTopLimitCone (printedLocalSystemsDiagram tailGermSpaces.{u} ψ)),
      Nonempty (HomotopyCategory.mk
        (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up tailGermProVertex.{u})) ≅
        HomotopyCategory.mk L.apex)) := by
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨hAdj, hLim⟩ := coherentLocalSystems_printedAdjunction.{u}
  obtain ⟨ε, hε⟩ := hAdj.exists_isUniversalArrowTo
  exact ⟨hAdj,
    ⟨ε, hε, fun K ↦ isIso_coherentLocalSystems_counit_representable ε hε K,
      not_isIso_coherentLocalSystems_counit_tailGerm ε⟩,
    not_nonempty_iso_coherentShapeFunctor_tailGermProVertex,
    hLim tailGermSpaces.{u} isProSpace_tailGermSpaces_toposShape⟩

end CounitFailureAndContrast

end

end HigherToposTheory.ProSpaceShapeCounitFailureUnconditional
