module

public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
public import HigherToposTheory.Chapter6.PointedCotensorMaps
import all HigherToposTheory.Chapter6.PointedCotensorMaps
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.ArrowShapePushoutPullbacks
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.RelativeHomotopyInfinityToposExactness
import all HigherToposTheory.Chapter6.RelativeHomotopyPullbackIdentification
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Foundations.SimplicialHomotopyGroups
import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.SphereComultiplication
import HigherToposTheory.Chapter1.HomotopyGroupoids
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-!
# Group multiplication compatibility for the degree-0 action (HTT Remark 6.5.1.5)

Given an ∞-topos `X`, a morphism `f : Edge x y` in `X`, and a realization
`S : RelativeHomotopySeq f` in `E := pointSlice X x`, this module upgrades the degree-0 action
`act : G × F ⟶ F` (`G := S.pullObj 1`, `F := S.relObj 0`, `D := S.domObj 0`) of
`HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction` to a full group action compatible
with the canonical `f^* π₁(y)` group structure (`SphereHomotopyGroupObjects` /
`SphereComultiplication`):

1. **Simplicial double-action shape (`bigonShape`, `act2Base`, `pullAct2Shape`, `act2Shape`):**
   Gluing a second upper edge `Δ[1]` to `∂Δ[2]` along `∂Δ[1]` produces `act2Base = ∂Δ[2] ⨿_{∂Δ[1]} Δ[1]`
   with three sphere maps `act2Sphere1, act2Sphere2, act2Sphere12 : ∂Δ[2] ⟶ act2Base`.
   Pushout-to-pullback (`exists_isPullbackSquare_edgeConeEval_of_isPushout`) exhibits the arrow-shape
   limits `lim(pullAct2Shape) ≃ G_raw × G_raw` and `lim(act2Shape) ≃ (G_raw × F_raw) × G_raw`.
2. **Simplicial `π₁` multiplication identity (`sphereClass_act2_mul`):**
   In every Kan complex `K`, the injective group homomorphism
   `loopOfPi1 : SimplicialHomotopyGroup K 1 k₀ → (mk k₀ ⟶ mk k₀)` verifies
   `sphereClass (act2Sphere12 ≫ G) = sphereClass (act2Sphere1 ≫ G) * sphereClass (act2Sphere2 ≫ G)`,
   hence `cotensorMap act2Sphere12 = lift (cotensorMap act2Sphere1) (cotensorMap act2Sphere2) ≫ μ[y^{S¹}]`
   in `ho(pointSlice X y)`.
3. **Group multiplication & associativity laws (`PointedDegreeZeroGroupAction` and
   `PointedDegreeZeroGroupActionInDisc`):**
   With respect to the canonical `GrpObj` structure on `G = f^* π₁(y)` (in `ho(pointSlice X x)`
   and in the ordinary topos `Disc(X_{/x}) = discreteObjectsCategory (pointSlice X x)`):
   - the canonical action `act : G × F ⟶ F` (which satisfies `act(g, pt_F) = δ₁(g)`) satisfies the
     right-action multiplication law `act(g₁ * g₂, x) = act(g₂, act(g₁, x))`;
   - the inverted action `leftAct := (ι[G] ▷ F) ≫ act : G × F ⟶ F` satisfies the exact left-action
     multiplication/associativity law `(μ[G] ▷ F) ≫ leftAct = (α_ G G F).hom ≫ (G ◁ leftAct) ≫ leftAct`
     (i.e. `(g₁ * g₂) · x = g₁ · (g₂ · x)`), together with the unit law, `i₀`-invariance,
     `leftAct(g, pt_F) = δ₁(g⁻¹)`, and effective-epimorphism orbit map, both in `ho(pointSlice X x)`
     and as commutative diagrams in `Disc(X_{/x})`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

namespace HigherToposTheory.RelativeHomotopySequence

universe u

public section

noncomputable section

/-! ### Section 1: The bigon and double-action arrow shapes -/

section DoubleActionShapes

/-- Two copies of `Upper 0 = Δ[1]` glued along their common boundary `Equator 0 = ∂Δ[1]`. -/
abbrev bigonShape : SSet.{u} :=
  pushout (equatorUpper.{u} 0) (equatorUpper.{u} 0)

abbrev bigonInl : Upper.{u} 0 ⟶ bigonShape.{u} := pushout.inl _ _
abbrev bigonInr : Upper.{u} 0 ⟶ bigonShape.{u} := pushout.inr _ _

instance mono_bigonInl : Mono bigonInl.{u} :=
  Adhesive.mono_of_isPushout_of_mono_left
    (IsPushout.of_hasPushout (equatorUpper.{u} 0) (equatorUpper.{u} 0)).flip

instance mono_bigonInr : Mono bigonInr.{u} :=
  Adhesive.mono_of_isPushout_of_mono_left
    (IsPushout.of_hasPushout (equatorUpper.{u} 0) (equatorUpper.{u} 0))

theorem finite_bigonShape : (bigonShape.{u}).Finite := by
  have : Epi (coprod.desc bigonInl.{u} bigonInr.{u}) := ⟨fun a b hab ↦ pushout.hom_ext
    (by simpa using coprod.inl ≫= hab) (by simpa using coprod.inr ≫= hab)⟩
  exact SSet.finite_of_epi (coprod.desc bigonInl.{u} bigonInr.{u})

/-- Distinguished basepoint vertex of `bigonShape` (vertex `1` of `Upper 0 = Δ[1]`). -/
def bigonVertex : (bigonShape.{u}) _⦋0⦌ :=
  bigonInl.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last 1))

theorem const_bigonVertex_eq_inl :
    (SSet.const bigonVertex.{u} : (Δ[0] : SSet.{u}) ⟶ bigonShape.{u}) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) ≫ bigonInl.{u} := by
  rw [SSet.const_comp]; rfl

theorem const_bigonVertex_eq_inr :
    (SSet.const bigonVertex.{u} : (Δ[0] : SSet.{u}) ⟶ bigonShape.{u}) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) ≫ bigonInr.{u} := by
  rw [const_bigonVertex_eq_inl]
  change (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (0 + 1))) : (Δ[0] : SSet.{u}) ⟶ Upper.{u} 0) ≫
      bigonInl.{u} = _
  rw [← equatorLastVertex_upper 0, Category.assoc, pushout.condition,
    ← Category.assoc, equatorLastVertex_upper 0]

/-- Collapse the lower hemisphere `Lower 0 = Δ[0] ⋆ ∂Δ[1]` onto `Upper 0 = Δ[1]` via
`stdSimplex.σ 0 : Δ[2] ⟶ Δ[1]`, sending `0, 1 ↦ 0` and `2 ↦ 1`. -/
def collapseLowerToUpper : Lower.{u} 0 ⟶ Upper.{u} 0 :=
  lowerSphere.{u} 0 ≫ (boundary 2).ι ≫ stdSimplex.σ (0 : Fin 2)

@[reassoc (attr := simp)]
theorem equatorLower_comp_collapseLowerToUpper :
    equatorLower.{u} 0 ≫ collapseLowerToUpper.{u} = equatorUpper.{u} 0 := by
  dsimp only [collapseLowerToUpper]
  rw [← Category.assoc, (isPushout_hemispheres 0).w, Category.assoc, upperSphere,
    boundary.ι_ι_assoc]
  have h : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_self stdSimplex (i := (0 : Fin 2))
  rw [h, Category.comp_id]

/-- Quotient map `∂Δ[2] ⟶ bigonShape` collapsing the `d₂` edge (`0 → 1`) to a point,
sending `d₁` (`0 → 2`) to `bigonInl`, and `d₀` (`1 → 2`) to `bigonInr`. -/
def sphereToBigon : Sphere.{u} 0 ⟶ bigonShape.{u} :=
  (isPushout_hemispheres.{u} 0).desc
    (collapseLowerToUpper.{u} ≫ bigonInl.{u})
    bigonInr.{u}
    (by rw [equatorLower_comp_collapseLowerToUpper_assoc]; exact pushout.condition)

@[reassoc (attr := simp)]
theorem lowerSphere_comp_sphereToBigon :
    lowerSphere.{u} 0 ≫ sphereToBigon.{u} = collapseLowerToUpper.{u} ≫ bigonInl.{u} :=
  (isPushout_hemispheres.{u} 0).inl_desc _ _ _

@[reassoc (attr := simp)]
theorem upperSphere_comp_sphereToBigon :
    upperSphere.{u} 0 ≫ sphereToBigon.{u} = bigonInr.{u} :=
  (isPushout_hemispheres.{u} 0).inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem boundary_ι_succ_factors_lower (k : Fin 2) :
    ∃ s : (Δ[1] : SSet.{u}) ⟶ Lower.{u} 0,
      s ≫ lowerSphere.{u} 0 = boundary.ι (k.succ : Fin 3) := by
  let s : (Δ[1] : SSet.{u}) ⟶ Lower.{u} 0 :=
    (prefixPointJoinStdIso.{u} 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ boundary.ι k)
  refine ⟨s, ?_⟩
  apply (cancel_mono (boundary 2).ι).1
  rw [Category.assoc, lowerSphere, prefixPointJoinBoundaryToBoundary_ι, boundary.ι_ι]
  dsimp only [s, Equator]
  change (prefixPointJoinStdIso.{u} 0).inv ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ boundary.ι k) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary (0 + 1)).ι)) ≫
      (prefixPointJoinStdIso.{u} (0 + 1)).hom = stdSimplex.δ k.succ
  rw [← Functor.map_comp]
  have hMap : (𝟙 (Δ[0] : SSet.{u}) ×ₘ boundary.ι k) ≫ (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary (0 + 1)).ι) =
      𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ k := by
    rw [CategoryTheory.prod_comp, Category.id_comp, boundary.ι_ι]
  rw [hMap]
  have h := prefixPointJoinStdIso_map_delta.{u} (n := 0) k
  exact (congrArg ((prefixPointJoinStdIso.{u} 0).inv ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)

@[reassoc (attr := simp)]
theorem boundary_ι_zero_comp_sphereToBigon :
    boundary.ι (0 : Fin 3) ≫ sphereToBigon.{u} = bigonInr.{u} :=
  upperSphere_comp_sphereToBigon

@[reassoc (attr := simp)]
theorem boundary_ι_one_comp_sphereToBigon :
    boundary.ι (1 : Fin 3) ≫ sphereToBigon.{u} = bigonInl.{u} := by
  obtain ⟨s, hs⟩ := boundary_ι_succ_factors_lower.{u} (0 : Fin 2)
  have hs' : s ≫ lowerSphere.{u} 0 = boundary.ι (1 : Fin 3) := hs
  rw [← hs', Category.assoc, lowerSphere_comp_sphereToBigon, collapseLowerToUpper,
    ← Category.assoc, ← Category.assoc s, hs', boundary.ι_ι_assoc]
  have h : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (0 : Fin 2))
  rw [h, Category.id_comp]

@[reassoc (attr := simp)]
theorem boundary_ι_two_comp_sphereToBigon :
    boundary.ι (2 : Fin 3) ≫ sphereToBigon.{u} =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ bigonInl.{u} := by
  obtain ⟨s, hs⟩ := boundary_ι_succ_factors_lower.{u} (1 : Fin 2)
  have hs' : s ≫ lowerSphere.{u} 0 = boundary.ι (2 : Fin 3) := hs
  rw [← hs', Category.assoc, lowerSphere_comp_sphereToBigon, collapseLowerToUpper,
    ← Category.assoc, ← Category.assoc s, hs', boundary.ι_ι_assoc]
  have h : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i
    fin_cases i <;> rfl
  rw [h, Category.assoc]

theorem const_boundaryLastVertex_comp_sphereToBigon :
    (SSet.const (boundaryLastVertex.{u} 1) : (Δ[0] : SSet.{u}) ⟶ Sphere.{u} 0) ≫
      sphereToBigon.{u} = SSet.const bigonVertex.{u} := by
  rw [← equatorLastVertex_sphere 0, Category.assoc, Category.assoc,
    upperSphere_comp_sphereToBigon, ← Category.assoc, equatorLastVertex_upper 0]
  exact const_bigonVertex_eq_inr.symm

set_option maxHeartbeats 400000 in
/-- `sphereToBigon : ∂Δ[2] ⟶ bigonShape` is the pushout of `Δ[1] ⟶ Δ[0]` along
`boundary.ι 2 : Δ[1] ↪ ∂Δ[2]`. -/
theorem isPushout_sphereToBigon :
    IsPushout (boundary.ι (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Sphere.{u} 0)
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      sphereToBigon.{u}
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ bigonInl.{u}) := by
  have h0_eq : (boundary.ι (0 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (1 : Fin 3) :
      (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
      boundary.ι (0 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (0 : Fin 3) := by
    apply (cancel_mono (boundary 2).ι).1
    simp only [Category.assoc, boundary.ι_ι]
    rw [equatorUpper, boundary.ι_ι_assoc, boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have h1_eq : (boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (1 : Fin 3) :
      (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (2 : Fin 3) := by
    apply (cancel_mono (boundary 2).ι).1
    simp only [Category.assoc, boundary.ι_ι]
    rw [equatorUpper, boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have h2_eq : (boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (0 : Fin 3) :
      (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (2 : Fin 3) := by
    apply (cancel_mono (boundary 2).ι).1
    simp only [Category.assoc, boundary.ι_ι]
    rw [equatorUpper, boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have h0c : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ boundary.ι (1 : Fin 3) :
      (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (2 : Fin 3) := by
    apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  let desc : (s : PushoutCocone (boundary.ι (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Sphere.{u} 0)
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) → (bigonShape.{u} ⟶ s.pt) := fun s ↦
    pushout.desc (boundary.ι (1 : Fin 3) ≫ s.inl) (boundary.ι (0 : Fin 3) ≫ s.inl) (by
      apply boundary.hom_ext; intro k
      fin_cases k
      · change (boundary.ι (0 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (1 : Fin 3) ≫ s.inl) =
          boundary.ι (0 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (0 : Fin 3) ≫ s.inl
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ s.inl) h0_eq
      · change (boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (1 : Fin 3) ≫ s.inl) =
          boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (0 : Fin 3) ≫ s.inl
        have hL : (boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (1 : Fin 3)) ≫ s.inl =
            (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ s.inr := by
          rw [h1_eq, Category.assoc, s.condition, Category.assoc]
        have hR : (boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 ≫ boundary.ι (0 : Fin 3)) ≫ s.inl =
            (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫ s.inr := by
          rw [h2_eq, Category.assoc, s.condition, Category.assoc]
        simp only [← Category.assoc] at hL hR ⊢
        rw [hL, hR]
        exact congrArg (· ≫ s.inr) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hdesc_inl : ∀ s, bigonInl.{u} ≫ desc s = boundary.ι (1 : Fin 3) ≫ s.inl :=
    fun s ↦ pushout.inl_desc (boundary.ι (1 : Fin 3) ≫ s.inl) (boundary.ι (0 : Fin 3) ≫ s.inl) _
  have hdesc_inr : ∀ s, bigonInr.{u} ≫ desc s = boundary.ι (0 : Fin 3) ≫ s.inl :=
    fun s ↦ pushout.inr_desc (boundary.ι (1 : Fin 3) ≫ s.inl) (boundary.ι (0 : Fin 3) ≫ s.inl) _
  refine ⟨⟨boundary_ι_two_comp_sphereToBigon⟩, ⟨PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_⟩⟩
  · intro s
    apply boundary.hom_ext; intro j
    fin_cases j
    · change boundary.ι (0 : Fin 3) ≫ sphereToBigon.{u} ≫ desc s = boundary.ι (0 : Fin 3) ≫ s.inl
      rw [← Category.assoc, boundary_ι_zero_comp_sphereToBigon, hdesc_inr]
    · change boundary.ι (1 : Fin 3) ≫ sphereToBigon.{u} ≫ desc s = boundary.ι (1 : Fin 3) ≫ s.inl
      rw [← Category.assoc, boundary_ι_one_comp_sphereToBigon, hdesc_inl]
    · change boundary.ι (2 : Fin 3) ≫ sphereToBigon.{u} ≫ desc s = boundary.ι (2 : Fin 3) ≫ s.inl
      rw [← Category.assoc, boundary_ι_two_comp_sphereToBigon, Category.assoc, Category.assoc,
        hdesc_inl, ← Category.assoc (SSet.const _), h0c, Category.assoc, s.condition,
        ← Category.assoc, ← Category.assoc]
      have hId : ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          stdSimplex.δ (1 : Fin 2)) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId]
  · intro s
    rw [Category.assoc, hdesc_inl, ← Category.assoc, h0c, Category.assoc, s.condition,
      ← Category.assoc]
    have hId : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) =
        𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId, Category.id_comp]
  · intro s m hm _
    apply pushout.hom_ext
    · rw [pushout.inl_desc, ← hm, ← Category.assoc, boundary_ι_one_comp_sphereToBigon]
    · rw [pushout.inr_desc, ← hm, ← Category.assoc, boundary_ι_zero_comp_sphereToBigon]

/-- Restricting constant overcategories at `z` along `sphereToBigon : ∂Δ[2] ⟶ bigonShape`
is a categorical equivalence. -/
theorem categoricalEquivalences_restrict_sphereToBigon {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) :
    categoricalEquivalences (simplicialOvercategoryRestrict sphereToBigon.{u}
      (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) := by
  have sq := isPullback_simplicialOvercategoryRestrict_of_isPushout isPushout_sphereToBigon.{u}
    (SSet.comp_const _ z) (SSet.comp_const _ z) (SSet.comp_const _ z) (SSet.comp_const _ z)
  let : (simplicialOvercategory (SSet.const z : Sphere.{u} 0 ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : bigonShape.{u} ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : Mono (boundary.ι (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Sphere.{u} 0) :=
    mono_of_mono_fac (boundary.ι_ι (2 : Fin 3))
  have hf : quasicategoryIsofibrations
      (simplicialOvercategoryRestrict (boundary.ι (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Sphere.{u} 0)
        (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryRestrict _ _)
  have hFrom : categoricalEquivalences
      (simplicialOvercategoryRestrict (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
        (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) :=
    categoricalEquivalences_restrict_from_upper z 0
  have sqId : IsPullback
      (𝟙 (simplicialOvercategory (SSet.const z : Sphere.{u} 0 ⟶ C)))
      (simplicialOvercategoryRestrict (boundary.ι (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Sphere.{u} 0)
        (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z))
      (simplicialOvercategoryRestrict (boundary.ι (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Sphere.{u} 0)
        (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z))
      (𝟙 (simplicialOvercategory (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact categoricalEquivalences_of_pullbackMap sq.flip sqId.flip hf hf
    (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
    hFrom (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
    (by
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr boundary_ι_two_comp_sphereToBigon _ _)
    (by rw [Category.comp_id])

/-- The double-action base simplicial set `∂Δ[2] ⨿_{∂Δ[1]} Δ[1]` obtained by gluing a second
upper hemisphere `Upper 0 = Δ[1]` to `Sphere 0 = ∂Δ[2]` along `Equator 0 = ∂Δ[1]`. -/
abbrev act2Base : SSet.{u} :=
  pushout (equatorUpper.{u} 0 ≫ upperSphere.{u} 0) (equatorUpper.{u} 0)

abbrev act2Inl : Sphere.{u} 0 ⟶ act2Base.{u} := pushout.inl _ _
abbrev act2Inr : Upper.{u} 0 ⟶ act2Base.{u} := pushout.inr _ _

theorem finite_act2Base : (act2Base.{u}).Finite := by
  have : Epi (coprod.desc act2Inl.{u} act2Inr.{u}) := ⟨fun a b hab ↦ pushout.hom_ext
    (by simpa using coprod.inl ≫= hab) (by simpa using coprod.inr ≫= hab)⟩
  exact SSet.finite_of_epi (coprod.desc act2Inl.{u} act2Inr.{u})

/-- Canonical map `bigonShape ⟶ act2Base` sending `bigonInl` to the original upper hemisphere
`upperSphere 0 ≫ act2Inl` and `bigonInr` to the second upper hemisphere `act2Inr`. -/
def bigonToAct2 : bigonShape.{u} ⟶ act2Base.{u} :=
  pushout.desc (upperSphere.{u} 0 ≫ act2Inl.{u}) act2Inr.{u}
    (by rw [← Category.assoc]; exact pushout.condition)

@[reassoc (attr := simp)]
theorem bigonInl_comp_bigonToAct2 :
    bigonInl.{u} ≫ bigonToAct2.{u} = upperSphere.{u} 0 ≫ act2Inl.{u} :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem bigonInr_comp_bigonToAct2 :
    bigonInr.{u} ≫ bigonToAct2.{u} = act2Inr.{u} :=
  pushout.inr_desc _ _ _

/-- `act2Base` is the pushout of `bigonShape` and `Sphere 0` along `Upper 0` (`upperSphere 0` and
`bigonInl`). -/
theorem isPushout_act2Base_bigon :
    IsPushout bigonInl.{u} (upperSphere.{u} 0) bigonToAct2.{u} act2Inl.{u} := by
  refine ⟨⟨bigonInl_comp_bigonToAct2⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    refine pushout.desc s.inr (bigonInr.{u} ≫ s.inl) ?_
    rw [Category.assoc, ← s.condition, ← Category.assoc, pushout.condition, Category.assoc]
  · intro s
    apply pushout.hom_ext
    · rw [bigonInl_comp_bigonToAct2_assoc, pushout.inl_desc, s.condition]
    · rw [bigonInr_comp_bigonToAct2_assoc, pushout.inr_desc]
  · intro s; exact pushout.inl_desc _ _ _
  · intro s m hm₁ hm₂
    apply pushout.hom_ext
    · rw [pushout.inl_desc]; exact hm₂
    · rw [pushout.inr_desc, ← hm₁, ← Category.assoc, bigonInr_comp_bigonToAct2]

/-- First sphere map `T₁ : ∂Δ[2] ⟶ act2Base` (`act2Inl`). -/
abbrev act2Sphere1 : Sphere.{u} 0 ⟶ act2Base.{u} := act2Inl.{u}

/-- Second sphere map `T₂ : ∂Δ[2] ⟶ act2Base` (`sphereToBigon ≫ bigonToAct2`). -/
def act2Sphere2 : Sphere.{u} 0 ⟶ act2Base.{u} :=
  sphereToBigon.{u} ≫ bigonToAct2.{u}

/-- Composite sphere map `T₁₂ : ∂Δ[2] ⟶ act2Base`, equal to `lowerSphere 0 ≫ act2Inl` on
`Lower 0` and `act2Inr` on `Upper 0`. -/
def act2Sphere12 : Sphere.{u} 0 ⟶ act2Base.{u} :=
  (isPushout_hemispheres.{u} 0).desc (lowerSphere.{u} 0 ≫ act2Inl.{u}) act2Inr.{u}
    (by
      rw [← Category.assoc, (isPushout_hemispheres 0).w, Category.assoc]
      exact pushout.condition (f := equatorUpper.{u} 0 ≫ upperSphere.{u} 0) (g := equatorUpper.{u} 0))

@[reassoc (attr := simp)]
theorem lowerSphere_comp_act2Sphere2 :
    lowerSphere.{u} 0 ≫ act2Sphere2.{u} =
      collapseLowerToUpper.{u} ≫ upperSphere.{u} 0 ≫ act2Inl.{u} := by
  rw [act2Sphere2, lowerSphere_comp_sphereToBigon_assoc, bigonInl_comp_bigonToAct2]

@[reassoc (attr := simp)]
theorem upperSphere_comp_act2Sphere2 :
    upperSphere.{u} 0 ≫ act2Sphere2.{u} = act2Inr.{u} := by
  rw [act2Sphere2, upperSphere_comp_sphereToBigon_assoc, bigonInr_comp_bigonToAct2]

@[reassoc (attr := simp)]
theorem lowerSphere_comp_act2Sphere12 :
    lowerSphere.{u} 0 ≫ act2Sphere12.{u} = lowerSphere.{u} 0 ≫ act2Inl.{u} :=
  (isPushout_hemispheres.{u} 0).inl_desc _ _ _

@[reassoc (attr := simp)]
theorem upperSphere_comp_act2Sphere12 :
    upperSphere.{u} 0 ≫ act2Sphere12.{u} = act2Inr.{u} :=
  (isPushout_hemispheres.{u} 0).inr_desc _ _ _

/-- Distinguished basepoint vertex of `act2Base` (`boundaryLastVertex 1` under `act2Inl`). -/
def act2BaseVertex : (act2Base.{u}) _⦋0⦌ :=
  act2Inl.{u}.app (op ⦋0⦌) (boundaryLastVertex.{u} 1)

theorem const_act2BaseVertex_eq_sphere1 :
    (SSet.const act2BaseVertex.{u} : (Δ[0] : SSet.{u}) ⟶ act2Base.{u}) =
      SSet.const (boundaryLastVertex.{u} 1) ≫ act2Sphere1.{u} := by
  rw [SSet.const_comp]; rfl

theorem const_act2BaseVertex_eq_inr :
    (SSet.const act2BaseVertex.{u} : (Δ[0] : SSet.{u}) ⟶ act2Base.{u}) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) ≫ act2Inr.{u} := by
  rw [const_act2BaseVertex_eq_sphere1, ← equatorLastVertex_sphere 0,
    Category.assoc, pushout.condition (f := equatorUpper.{u} 0 ≫ upperSphere.{u} 0)
      (g := equatorUpper.{u} 0),
    ← Category.assoc, equatorLastVertex_upper 0]

theorem const_act2BaseVertex_eq_bigon :
    (SSet.const act2BaseVertex.{u} : (Δ[0] : SSet.{u}) ⟶ act2Base.{u}) =
      SSet.const bigonVertex.{u} ≫ bigonToAct2.{u} := by
  rw [const_bigonVertex_eq_inr, Category.assoc, bigonInr_comp_bigonToAct2,
    const_act2BaseVertex_eq_inr]

theorem const_act2BaseVertex_eq_sphere2 :
    (SSet.const act2BaseVertex.{u} : (Δ[0] : SSet.{u}) ⟶ act2Base.{u}) =
      SSet.const (boundaryLastVertex.{u} 1) ≫ act2Sphere2.{u} := by
  rw [act2Sphere2, ← Category.assoc, const_boundaryLastVertex_comp_sphereToBigon,
    const_act2BaseVertex_eq_bigon]

theorem const_act2BaseVertex_eq_sphere12 :
    (SSet.const act2BaseVertex.{u} : (Δ[0] : SSet.{u}) ⟶ act2Base.{u}) =
      SSet.const (boundaryLastVertex.{u} 1) ≫ act2Sphere12.{u} := by
  rw [← equatorLastVertex_sphere 0, Category.assoc, Category.assoc,
    upperSphere_comp_act2Sphere12, ← Category.assoc, equatorLastVertex_upper 0]
  exact const_act2BaseVertex_eq_inr

/-- Arrow shapes for the bigon and double-action constructions. -/
abbrev upperPointShape : SSet.{u} :=
  arrowShape (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : (Δ[0] : SSet.{u}) ⟶ Upper.{u} 0)

abbrev bigonPullShape : SSet.{u} :=
  arrowShape (SSet.const bigonVertex.{u} : (Δ[0] : SSet.{u}) ⟶ bigonShape.{u})

abbrev pullAct2Shape : SSet.{u} :=
  arrowShape (SSet.const act2BaseVertex.{u} : (Δ[0] : SSet.{u}) ⟶ act2Base.{u})

abbrev act2Shape : SSet.{u} :=
  arrowShape (equatorUpper.{u} 0 ≫ act2Inr.{u})

theorem finite_upperPointShape : (upperPointShape.{u}).Finite := inferInstance

theorem finite_bigonPullShape : (bigonPullShape.{u}).Finite := by
  let : (bigonShape.{u}).Finite := finite_bigonShape
  infer_instance

theorem finite_pullAct2Shape : (pullAct2Shape.{u}).Finite := by
  let : (act2Base.{u}).Finite := finite_act2Base
  infer_instance

theorem finite_act2Shape : (act2Shape.{u}).Finite := by
  let : (act2Base.{u}).Finite := finite_act2Base
  infer_instance

def upperPointBase : (upperPointShape.{u}) _⦋0⦌ :=
  (arrowShapeZero _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

def bigonPullBase : (bigonPullShape.{u}) _⦋0⦌ :=
  (arrowShapeZero _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

def pullAct2Base : (pullAct2Shape.{u}) _⦋0⦌ :=
  (arrowShapeZero _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

def act2ShapeBase : (act2Shape.{u}) _⦋0⦌ :=
  (arrowShapeZero _).app (op ⦋0⦌) (boundaryLastVertex.{u} 0)

theorem upperPointBase_proj :
    (arrowShapeProj _).app (op ⦋0⦌) upperPointBase.{u} = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem bigonPullBase_proj :
    (arrowShapeProj _).app (op ⦋0⦌) bigonPullBase.{u} = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem pullAct2Base_proj :
    (arrowShapeProj _).app (op ⦋0⦌) pullAct2Base.{u} = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem act2ShapeBase_proj :
    (arrowShapeProj _).app (op ⦋0⦌) act2ShapeBase.{u} = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

/-- Arrow-shape maps for the bigon and double-action shapes. -/
def upperPointToId : upperPointShape.{u} ⟶ idArrowShape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Upper.{u} 0))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)

def upperPointToBigonPull : upperPointShape.{u} ⟶ bigonPullShape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) bigonInl.{u}
    (by rw [Category.id_comp, const_bigonVertex_eq_inl])

def upperPointToPull : upperPointShape.{u} ⟶ pullShape.{u} 1 :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) (upperSphere.{u} 0)
    (by rw [Category.id_comp, ← equatorLastVertex_sphere 0, ← Category.assoc,
      equatorLastVertex_upper 0])

def upperPointToAct : upperPointShape.{u} ⟶ degZeroActShape.{u} :=
  arrowShapeMap (SSet.const (boundaryLastVertex.{u} 0)) (upperSphere.{u} 0)
    (by rw [← Category.assoc, equatorLastVertex_upper 0])

def pullToBigonPull : pullShape.{u} 1 ⟶ bigonPullShape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) sphereToBigon.{u}
    (by rw [Category.id_comp, const_boundaryLastVertex_comp_sphereToBigon])

def bigonPullToPullAct2 : bigonPullShape.{u} ⟶ pullAct2Shape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) bigonToAct2.{u}
    (by rw [Category.id_comp, const_act2BaseVertex_eq_bigon])

def pullToPullAct2_1 : pullShape.{u} 1 ⟶ pullAct2Shape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) act2Sphere1.{u}
    (by rw [Category.id_comp, const_act2BaseVertex_eq_sphere1])

def pullToPullAct2_2 : pullShape.{u} 1 ⟶ pullAct2Shape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) act2Sphere2.{u}
    (by rw [Category.id_comp, const_act2BaseVertex_eq_sphere2])

def pullToPullAct2_12 : pullShape.{u} 1 ⟶ pullAct2Shape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) act2Sphere12.{u}
    (by rw [Category.id_comp, const_act2BaseVertex_eq_sphere12])

def pullAct2ToAct2 : pullAct2Shape.{u} ⟶ act2Shape.{u} :=
  arrowShapeMap (SSet.const (boundaryLastVertex.{u} 0)) (𝟙 act2Base.{u})
    (by rw [Category.comp_id, ← Category.assoc, equatorLastVertex_upper 0,
      const_act2BaseVertex_eq_inr])

def bigonPullToAct2 : bigonPullShape.{u} ⟶ act2Shape.{u} :=
  arrowShapeMap (SSet.const (boundaryLastVertex.{u} 0)) bigonToAct2.{u}
    (by
      rw [← Category.assoc, equatorLastVertex_upper 0, ← const_act2BaseVertex_eq_inr,
        const_act2BaseVertex_eq_bigon])

def actToAct2_1 : degZeroActShape.{u} ⟶ act2Shape.{u} :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) act2Sphere1.{u}
    (by rw [Category.id_comp]; exact pushout.condition.symm)

def actToAct2_2 : degZeroActShape.{u} ⟶ act2Shape.{u} :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) act2Sphere2.{u}
    (by rw [Category.id_comp, Category.assoc, upperSphere_comp_act2Sphere2])

def actToAct2_12 : degZeroActShape.{u} ⟶ act2Shape.{u} :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) act2Sphere12.{u}
    (by rw [Category.id_comp, Category.assoc, upperSphere_comp_act2Sphere12])

def hemiLowToHemiTgt : hemiLowShape.{u} ⟶ hemiTgtShape.{u} 0 :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) collapseLowerToUpper.{u}
    (by rw [Category.id_comp, equatorLower_comp_collapseLowerToUpper])

/-- Key compatibility identities between the three action maps `actToAct2_1`, `actToAct2_2`,
`actToAct2_12` and `hemiLow`, `hemiTgt`, `pullAct2`. -/
theorem hemiLowToHemiTgt_comp_hemiTgtToFibArrow :
    hemiLowToHemiTgt.{u} ≫ hemiTgtToFibArrow.{u} 0 = hemiLowToFibArrow.{u} := by
  dsimp only [hemiLowToHemiTgt, hemiTgtToFibArrow, hemiLowToFibArrow]
  rw [arrowShapeMap_comp]; congr 1

theorem hemiLowToAct_comp_actToAct2_12 :
    hemiLowToAct.{u} ≫ actToAct2_12.{u} = hemiLowToAct.{u} ≫ actToAct2_1.{u} := by
  dsimp only [hemiLowToAct, actToAct2_12, actToAct2_1]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]
  congr 1; exact lowerSphere_comp_act2Sphere12

theorem hemiTgtToAct_comp_actToAct2_12 :
    hemiTgtToAct.{u} ≫ actToAct2_12.{u} = hemiTgtToAct.{u} ≫ actToAct2_2.{u} := by
  dsimp only [hemiTgtToAct, actToAct2_12, actToAct2_2]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]
  congr 1
  rw [upperSphere_comp_act2Sphere12, upperSphere_comp_act2Sphere2]

theorem hemiLowToAct_comp_actToAct2_2 :
    hemiLowToAct.{u} ≫ actToAct2_2.{u} =
      hemiLowToHemiTgt.{u} ≫ hemiTgtToAct.{u} ≫ actToAct2_1.{u} := by
  dsimp only [hemiLowToAct, actToAct2_2, hemiLowToHemiTgt, hemiTgtToAct, actToAct2_1]
  rw [arrowShapeMap_comp, arrowShapeMap_comp, arrowShapeMap_comp]
  congr 1; exact lowerSphere_comp_act2Sphere2

theorem pullToBigonPull_comp_bigonPullToPullAct2 :
    pullToBigonPull.{u} ≫ bigonPullToPullAct2.{u} = pullToPullAct2_2.{u} := by
  dsimp only [pullToBigonPull, bigonPullToPullAct2, pullToPullAct2_2]
  rw [arrowShapeMap_comp]; congr 1

theorem pullToPullAct2_1_comp_pullAct2ToAct2 :
    pullToPullAct2_1.{u} ≫ pullAct2ToAct2.{u} = pullToAct.{u} ≫ actToAct2_1.{u} := by
  dsimp only [pullToPullAct2_1, pullAct2ToAct2, pullToAct, actToAct2_1]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1

theorem pullToPullAct2_2_comp_pullAct2ToAct2 :
    pullToPullAct2_2.{u} ≫ pullAct2ToAct2.{u} = pullToAct.{u} ≫ actToAct2_2.{u} := by
  dsimp only [pullToPullAct2_2, pullAct2ToAct2, pullToAct, actToAct2_2]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1

theorem pullToPullAct2_12_comp_pullAct2ToAct2 :
    pullToPullAct2_12.{u} ≫ pullAct2ToAct2.{u} = pullToAct.{u} ≫ actToAct2_12.{u} := by
  dsimp only [pullToPullAct2_12, pullAct2ToAct2, pullToAct, actToAct2_12]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1

theorem bigonPullToPullAct2_comp_pullAct2ToAct2 :
    bigonPullToPullAct2.{u} ≫ pullAct2ToAct2.{u} = bigonPullToAct2.{u} := by
  dsimp only [bigonPullToPullAct2, pullAct2ToAct2, bigonPullToAct2]
  rw [arrowShapeMap_comp]; congr 1

theorem pullToBigonPull_comp_bigonPullToAct2 :
    pullToBigonPull.{u} ≫ bigonPullToAct2.{u} = pullToAct.{u} ≫ actToAct2_2.{u} := by
  rw [← bigonPullToPullAct2_comp_pullAct2ToAct2, ← Category.assoc,
    pullToBigonPull_comp_bigonPullToPullAct2, pullToPullAct2_2_comp_pullAct2ToAct2]

/-- Categorical equivalences for `upperPointToId` and `pullToBigonPull`. -/
theorem categoricalEquivalences_restrict_upperPointToId {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) :
    categoricalEquivalences (simplicialOvercategoryRestrict upperPointToId.{u}
      (p := edgeDiagram f (arrowShapeProj (𝟙 (Δ[0] : SSet.{u}))))
      (r := edgeDiagram f (arrowShapeProj
        (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : (Δ[0] : SSet.{u}) ⟶ Upper.{u} 0)))
      (edgeDiagram_precomp f _ (by unfold upperPointToId; exact arrowShapeMap_proj _ _ _))) :=
  categoricalEquivalences_restrict_arrowShapeMap f (𝟙 (Δ[0] : SSet.{u}))
    (stdSimplex.isTerminalObj₀.from (Upper.{u} 0))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by rw [simplicialOvercategoryRestrict_id]; exact categoricalEquivalences.id_mem _)
    (by rw [simplicialOvercategoryRestrict_id]; exact categoricalEquivalences.id_mem _)
    (categoricalEquivalences_restrict_from_upper y 0)

theorem categoricalEquivalences_restrict_pullToBigonPull {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) :
    categoricalEquivalences (simplicialOvercategoryRestrict pullToBigonPull.{u}
      (p := edgeDiagram f (arrowShapeProj (SSet.const bigonVertex.{u})))
      (r := edgeDiagram f (arrowShapeProj (SSet.const (boundaryLastVertex.{u} 1))))
      (edgeDiagram_precomp f _ (by unfold pullToBigonPull; exact arrowShapeMap_proj _ _ _))) :=
  categoricalEquivalences_restrict_arrowShapeMap f (𝟙 (Δ[0] : SSet.{u}))
    sphereToBigon.{u}
    (by rw [Category.id_comp, const_boundaryLastVertex_comp_sphereToBigon])
    (by rw [simplicialOvercategoryRestrict_id]; exact categoricalEquivalences.id_mem _)
    (by rw [simplicialOvercategoryRestrict_id]; exact categoricalEquivalences.id_mem _)
    (categoricalEquivalences_restrict_sphereToBigon y)

/-- `upperPointToBigonPull` is a monomorphism (pushout of `bigonInl` on the right). -/
instance mono_upperPointToBigonPull : Mono upperPointToBigonPull.{u} := by
  have hPush : IsPushout
      (arrowShapeInr (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :
        (Δ[0] : SSet.{u}) ⟶ Upper.{u} 0))
      bigonInl.{u}
      upperPointToBigonPull.{u}
      (arrowShapeInr (SSet.const bigonVertex.{u})) := by
    refine ⟨⟨by rw [upperPointToBigonPull, arrowShapeInr_map]⟩,
      ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      refine pushout.desc (arrowShapeInl _ ≫ s.inl) s.inr ?_
      rw [← Category.assoc, pushout.condition, Category.assoc, s.condition, ← Category.assoc,
        const_bigonVertex_eq_inl]
    · intro s
      apply pushout.hom_ext
      · rw [upperPointToBigonPull, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp,
          pushout.inl_desc]
      · rw [upperPointToBigonPull, arrowShapeInr_map_assoc, pushout.inr_desc, s.condition]
    · intro s; exact pushout.inr_desc _ _ _
    · intro s m hm₁ hm₂
      apply pushout.hom_ext
      · rw [pushout.inl_desc, ← hm₁, upperPointToBigonPull, arrowShapeInl_map_assoc,
          id_whiskerRight, Category.id_comp]
      · rw [pushout.inr_desc]; exact hm₂
  exact Adhesive.mono_of_isPushout_of_mono_left hPush.flip

/-- **Pushout decomposition 1:** `pullAct2Shape ≅ pullShape 1 ⨿_{upperPointShape} bigonPullShape`. -/
theorem isPushout_pullAct2 :
    IsPushout upperPointToBigonPull.{u} upperPointToPull.{u}
      bigonPullToPullAct2.{u} pullToPullAct2_1.{u} := by
  have hComm : upperPointToBigonPull.{u} ≫ bigonPullToPullAct2.{u} =
      upperPointToPull.{u} ≫ pullToPullAct2_1.{u} := by
    dsimp only [upperPointToBigonPull, bigonPullToPullAct2, upperPointToPull, pullToPullAct2_1]
    rw [arrowShapeMap_comp, arrowShapeMap_comp]
    congr 1; exact bigonInl_comp_bigonToAct2
  refine ⟨⟨hComm⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    have hBase : (arrowShapeInr _ ≫ s.inr) ≫ 𝟙 _ = _ := rfl
    have hEqB : bigonInl.{u} ≫ (arrowShapeInr _ ≫ s.inl) =
        upperSphere.{u} 0 ≫ (arrowShapeInr _ ≫ s.inr) := by
      have h := congrArg (arrowShapeInr _ ≫ ·) s.condition
      simpa only [upperPointToBigonPull, upperPointToPull, arrowShapeInr_map_assoc] using h
    let gB : act2Base.{u} ⟶ s.pt :=
      isPushout_act2Base_bigon.desc (arrowShapeInr _ ≫ s.inl) (arrowShapeInr _ ≫ s.inr) hEqB
    refine pushout.desc (arrowShapeInl _ ≫ s.inr) gB ?_
    rw [← Category.assoc, pushout.condition, Category.assoc,
      const_act2BaseVertex_eq_sphere1, Category.assoc, isPushout_act2Base_bigon.inr_desc]
  · intro s
    apply pushout.hom_ext
    · rw [bigonPullToPullAct2, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp,
        pushout.inl_desc]
      have h := congrArg (arrowShapeInl _ ≫ ·) s.condition
      simpa only [upperPointToBigonPull, upperPointToPull, arrowShapeInl_map_assoc,
        id_whiskerRight, Category.id_comp] using h.symm
    · rw [bigonPullToPullAct2, arrowShapeInr_map_assoc, pushout.inr_desc,
        isPushout_act2Base_bigon.inl_desc]
  · intro s
    apply pushout.hom_ext
    · rw [pullToPullAct2_1, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp,
        pushout.inl_desc]
    · rw [pullToPullAct2_1, arrowShapeInr_map_assoc, pushout.inr_desc,
        isPushout_act2Base_bigon.inr_desc]
  · intro s m hm₁ hm₂
    apply pushout.hom_ext
    · rw [pushout.inl_desc, ← hm₂, pullToPullAct2_1, arrowShapeInl_map_assoc,
        id_whiskerRight, Category.id_comp]
    · rw [pushout.inr_desc]
      apply isPushout_act2Base_bigon.hom_ext
      · rw [isPushout_act2Base_bigon.inl_desc, ← hm₁, bigonPullToPullAct2, arrowShapeInr_map_assoc]
      · rw [isPushout_act2Base_bigon.inr_desc, ← hm₂, pullToPullAct2_1, arrowShapeInr_map_assoc]

/-- **Pushout decomposition 2:** `act2Shape ≅ degZeroActShape ⨿_{upperPointShape} bigonPullShape`. -/
theorem isPushout_act2 :
    IsPushout upperPointToBigonPull.{u} upperPointToAct.{u}
      bigonPullToAct2.{u} actToAct2_1.{u} := by
  have hComm : upperPointToBigonPull.{u} ≫ bigonPullToAct2.{u} =
      upperPointToAct.{u} ≫ actToAct2_1.{u} := by
    dsimp only [upperPointToBigonPull, bigonPullToAct2, upperPointToAct, actToAct2_1]
    rw [arrowShapeMap_comp, arrowShapeMap_comp]
    congr 1; exact bigonInl_comp_bigonToAct2
  refine ⟨⟨hComm⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    have hEqB : bigonInl.{u} ≫ (arrowShapeInr _ ≫ s.inl) =
        upperSphere.{u} 0 ≫ (arrowShapeInr _ ≫ s.inr) := by
      have h := congrArg (arrowShapeInr _ ≫ ·) s.condition
      simpa only [upperPointToBigonPull, upperPointToAct, arrowShapeInr_map_assoc] using h
    let gB : act2Base.{u} ⟶ s.pt :=
      isPushout_act2Base_bigon.desc (arrowShapeInr _ ≫ s.inl) (arrowShapeInr _ ≫ s.inr) hEqB
    refine pushout.desc (arrowShapeInl _ ≫ s.inr) gB ?_
    rw [← Category.assoc, pushout.condition, Category.assoc,
      ← pushout.condition (f := equatorUpper.{u} 0 ≫ upperSphere.{u} 0) (g := equatorUpper.{u} 0),
      Category.assoc, Category.assoc]
    change equatorUpper.{u} 0 ≫ upperSphere.{u} 0 ≫ _ =
      equatorUpper.{u} 0 ≫ upperSphere.{u} 0 ≫ act2Inl.{u} ≫ gB
    rw [isPushout_act2Base_bigon.inr_desc]
  · intro s
    apply pushout.hom_ext
    · rw [bigonPullToAct2, arrowShapeInl_map_assoc, pushout.inl_desc]
      have h := congrArg (arrowShapeInl _ ≫ ·) s.condition
      simpa only [upperPointToBigonPull, upperPointToAct, arrowShapeInl_map_assoc,
        id_whiskerRight, Category.id_comp] using h.symm
    · rw [bigonPullToAct2, arrowShapeInr_map_assoc, pushout.inr_desc,
        isPushout_act2Base_bigon.inl_desc]
  · intro s
    apply pushout.hom_ext
    · rw [actToAct2_1, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp,
        pushout.inl_desc]
    · rw [actToAct2_1, arrowShapeInr_map_assoc, pushout.inr_desc,
        isPushout_act2Base_bigon.inr_desc]
  · intro s m hm₁ hm₂
    apply pushout.hom_ext
    · rw [pushout.inl_desc, ← hm₂, actToAct2_1, arrowShapeInl_map_assoc,
        id_whiskerRight, Category.id_comp]
    · rw [pushout.inr_desc]
      apply isPushout_act2Base_bigon.hom_ext
      · rw [isPushout_act2Base_bigon.inl_desc, ← hm₁, bigonPullToAct2, arrowShapeInr_map_assoc]
      · rw [isPushout_act2Base_bigon.inr_desc, ← hm₂, actToAct2_1, arrowShapeInr_map_assoc]

end DoubleActionShapes

/-! ### Section 2: Degree-1 `sphereClass` loop homomorphism and `act2Base` multiplication -/

section DegreeOneLoopHom

variable {K : SSet.{u}} [K.KanComplex]

private def triangleFaceEdge (g : (∂Δ[2] : SSet.{u}) ⟶ K) (j : Fin 3) :
    Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι j ≫ g)))
      (K.δ 0 (SSet.yonedaEquiv (boundary.ι j ≫ g))) :=
  Edge.mk' (SSet.yonedaEquiv (boundary.ι j ≫ g))

/-- The oriented loop `d₁(g)⁻¹ ≫ d₂(g) ≫ d₀(g) ∈ End_{ho(K)}(x)` associated to a pointed
triangle `g : ∂Δ[2] ⟶ K` sending vertex `2` (`boundaryLastVertex 1`) to `x`. -/
private def triangleLoop {x : K _⦋0⦌} (g : (∂Δ[2] : SSet.{u}) ⟶ K)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 1) = x) :
    HomotopyCategory.mk x ⟶ HomotopyCategory.mk x := by
  let : IsGroupoid K.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hv0 : K.δ 1 (SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ g)) =
      K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    congr 2; apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv1 : K.δ 0 (SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ g)) =
      K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    congr 2; apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv2a : K.δ 0 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g)) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg]
    have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (1 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = SSet.const (boundaryLastVertex 1) := by
      apply (cancel_mono (boundary 2).ι).1
      rw [Category.assoc, boundary.ι_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [h, SSet.const_comp, SSet.yonedaEquiv_const]
  have hv2b : K.δ 0 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g)) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg]
    have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = SSet.const (boundaryLastVertex 1) := by
      apply (cancel_mono (boundary 2).ι).1
      rw [Category.assoc, boundary.ι_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [h, SSet.const_comp, SSet.yonedaEquiv_const]
  let e₁ : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g))) x :=
    (triangleFaceEdge g 1).ofEq rfl hv2a
  let e₂ : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g)))
      (K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g))) :=
    (triangleFaceEdge g 2).ofEq hv0 hv1
  let e₀ : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g))) x :=
    (triangleFaceEdge g 0).ofEq rfl hv2b
  exact inv (homMk e₁) ≫ homMk e₂ ≫ homMk e₀

private theorem triangleLoop_eq {x : K _⦋0⦌} (g : (∂Δ[2] : SSet.{u}) ⟶ K)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 1) = x)
    [IsGroupoid K.HomotopyCategory]
    {a b : K _⦋0⦌} (e1 : Edge a x) (e2 : Edge a b) (e0 : Edge b x)
    (h1 : e1.edge = SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g))
    (h2 : e2.edge = SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ g))
    (h0 : e0.edge = SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g)) :
    triangleLoop g hg = inv (homMk e1) ≫ homMk e2 ≫ homMk e0 := by
  have ha : a = K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g)) := by
    rw [← e1.src_eq, h1]
  have hb : b = K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g)) := by
    rw [← e0.src_eq, h0]
  subst ha hb
  dsimp only [triangleLoop]
  have he1 : ∀ h, (triangleFaceEdge g 1).ofEq rfl h = e1 := fun _ ↦ Edge.ext h1.symm
  have he2 : ∀ h h', (triangleFaceEdge g 2).ofEq h h' = e2 := fun _ _ ↦ Edge.ext h2.symm
  have he0 : ∀ h, (triangleFaceEdge g 0).ofEq rfl h = e0 := fun _ ↦ Edge.ext h0.symm
  rw [he2, he0]
  exact congrArg (· ≫ homMk e2 ≫ homMk e0) (IsIso.inv_eq_inv.2 (congrArg homMk (he1 _)))

set_option maxHeartbeats 1200000 in
/-- `triangleLoop` is invariant under pointed homotopies `H : ∂Δ[2] ⊗ Δ[1] ⟶ K`. -/
private theorem triangleLoop_homotopy {x : K _⦋0⦌}
    (g g' : (∂Δ[2] : SSet.{u}) ⟶ K)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 1) = x)
    (hg' : g'.app (op ⦋0⦌) (boundaryLastVertex 1) = x)
    (H : (∂Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ K)
    (h0 : SSet.ι₀ ≫ H = g) (h1 : SSet.ι₁ ≫ H = g')
    (hpt : lift (SSet.const (boundaryLastVertex 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.const x) :
    triangleLoop g hg = triangleLoop g' hg' := by
  let : IsGroupoid K.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  have hι₀ (j : Fin 3) : SSet.ι₀ ≫ (boundary.ι j ▷ (Δ[1] : SSet.{u})) ≫ H = boundary.ι j ≫ g := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h0]
  have hι₁ (j : Fin 3) : SSet.ι₁ ≫ (boundary.ι j ▷ (Δ[1] : SSet.{u})) ≫ H = boundary.ι j ≫ g' := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h1]
  have hVert (j : Fin 3) (k : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 (Δ[1] : SSet.{u})) ≫
        (boundary.ι j ▷ (Δ[1] : SSet.{u})) ≫ H =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm k) ≫ boundary.ι j) (𝟙 (Δ[1] : SSet.{u})) ≫ H := by
    rw [← Category.assoc, lift_whiskerRight]
  have hv0_eq :
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ boundary.ι (2 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ boundary.ι (1 : Fin 3) := by
    apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv1_eq :
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ boundary.ι (2 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ boundary.ι (0 : Fin 3) := by
    apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv2_eq1 :
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ boundary.ι (1 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = SSet.const (boundaryLastVertex 1) := by
    apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv2_eq0 :
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ boundary.ι (0 : Fin 3) :
        (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) = SSet.const (boundaryLastVertex 1) := by
    apply (cancel_mono (boundary 2).ι).1
    rw [Category.assoc, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hAlg : ∀ {a₀ a₁ b₀ b₁ : K.HomotopyCategory}
      (e₁ : a₀ ⟶ HomotopyCategory.mk x) (e₂ : a₀ ⟶ a₁) (e₀ : a₁ ⟶ HomotopyCategory.mk x)
      (e₁' : b₀ ⟶ HomotopyCategory.mk x) (e₂' : b₀ ⟶ b₁) (e₀' : b₁ ⟶ HomotopyCategory.mk x)
      (v₀ : a₀ ⟶ b₀) (v₁ : a₁ ⟶ b₁),
      e₀ = v₁ ≫ e₀' → e₁ = v₀ ≫ e₁' → e₂ ≫ v₁ = v₀ ≫ e₂' →
      inv e₁ ≫ e₂ ≫ e₀ = inv e₁' ≫ e₂' ≫ e₀' := by
    intro a₀ a₁ b₀ b₁ e₁ e₂ e₀ e₁' e₂' e₀' v₀ v₁ he₀ he₁ he₂
    rw [he₀, he₁, IsIso.inv_comp, Category.assoc]
    rw [← Category.assoc e₂ v₁ e₀', he₂, Category.assoc, IsIso.inv_hom_id_assoc]
  -- Build the vertical edges `v₀, v₁` and verify the three commuting squares.
  let e₁ : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g))) x :=
    (triangleFaceEdge g 1).ofEq rfl (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg]
      have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
          SSet.const (boundaryLastVertex 1) := by
        rw [stdSimplex.δ_zero_eq_const]; exact hv2_eq1
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const])
  let e₁' : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g'))) x :=
    (triangleFaceEdge g' 1).ofEq rfl (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg']
      have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
          SSet.const (boundaryLastVertex 1) := by
        rw [stdSimplex.δ_zero_eq_const]; exact hv2_eq1
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const])
  let e₀ : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g))) x :=
    (triangleFaceEdge g 0).ofEq rfl (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg]
      have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
          SSet.const (boundaryLastVertex 1) := by
        rw [stdSimplex.δ_zero_eq_const]; exact hv2_eq0
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const])
  let e₀' : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g'))) x :=
    (triangleFaceEdge g' 0).ofEq rfl (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg']
      have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
          SSet.const (boundaryLastVertex 1) := by
        rw [stdSimplex.δ_zero_eq_const]; exact hv2_eq0
      rw [h, SSet.const_comp, SSet.yonedaEquiv_const])
  let e₂ : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g)))
      (K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g))) :=
    (triangleFaceEdge g 2).ofEq
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, stdSimplex.δ_one_eq_const, hv0_eq])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
        hv1_eq])
  let e₂' : Edge (K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g')))
      (K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g'))) :=
    (triangleFaceEdge g' 2).ofEq
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, stdSimplex.δ_one_eq_const, hv0_eq])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
        hv1_eq])
  let v₀Raw := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι (1 : Fin 3)) (𝟙 Δ[1]) ≫ H))
  let v₁Raw := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι (0 : Fin 3)) (𝟙 Δ[1]) ≫ H))
  have hv₀_src : K.δ 1 v₀Raw.edge = K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g)) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, ← h0]
    congr 1; rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id,
        stdSimplex.δ_one_eq_const, ← Category.assoc, SSet.comp_const]
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv₀_tgt : K.δ 0 v₀Raw.edge = K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ g')) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, ← h1]
    congr 1; rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id,
        stdSimplex.δ_one_eq_const, ← Category.assoc, SSet.comp_const]
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv₁_src : K.δ 1 v₁Raw.edge = K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g)) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, ← h0]
    congr 1; rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id,
        stdSimplex.δ_one_eq_const, ← Category.assoc, SSet.comp_const]
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hv₁_tgt : K.δ 0 v₁Raw.edge = K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ g')) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, ← h1]
    congr 1; rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id,
        stdSimplex.δ_one_eq_const, ← Category.assoc, SSet.comp_const]
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  let v₀ := v₀Raw.ofEq hv₀_src hv₀_tgt
  let v₁ := v₁Raw.ofEq hv₁_src hv₁_tgt
  have hConstEdge : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ K) = (Edge.id x).edge := by
    rw [← yonedaEquiv_symm_edge_id x, Equiv.apply_symm_apply]
  have hSqEq : ∀ {a b c d : K _⦋0⦌} {t : Edge a b} {b' : Edge c d} {l : Edge a c} {r : Edge b d}
      {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K},
      SSet.yonedaEquiv (SSet.ι₀ ≫ s) = t.edge →
      SSet.yonedaEquiv (SSet.ι₁ ≫ s) = b'.edge →
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ s) = l.edge →
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ s) = r.edge →
      homMk t ≫ homMk r = homMk l ≫ homMk b' := by
    intro a b c d t b' l r s ht hb' hl hr
    let hS : IsSquareWithSides s t l r b' :=
      { left := by
          rw [← ht, Equiv.symm_apply_apply]
          exact congrArg (· ≫ s) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
        top := by rw [← hl, Equiv.symm_apply_apply]
        bottom := by rw [← hr, Equiv.symm_apply_apply]
        right := by
          rw [← hb', Equiv.symm_apply_apply]
          exact congrArg (· ≫ s) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) }
    exact hS.homMk_comp_eq
  have hv0_eq1 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
      boundary.ι (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι (1 : Fin 3) := by
    rw [SSet.const_comp, SSet.const_comp]
    have h := congrArg SSet.yonedaEquiv hv0_eq
    rw [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact congrArg SSet.const h
  have hv1_eq1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
      boundary.ι (2 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι (0 : Fin 3) := by
    rw [SSet.const_comp, SSet.const_comp]
    have h := congrArg SSet.yonedaEquiv hv1_eq
    rw [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact congrArg SSet.const h
  have hv2_eq0_1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
      boundary.ι (0 : Fin 3) = SSet.const (boundaryLastVertex 1) := by
    rw [SSet.const_comp]
    have h := congrArg SSet.yonedaEquiv hv2_eq0
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact congrArg SSet.const h
  have hv2_eq1_1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
      boundary.ι (1 : Fin 3) = SSet.const (boundaryLastVertex 1) := by
    rw [SSet.const_comp]
    have h := congrArg SSet.yonedaEquiv hv2_eq1
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact congrArg SSet.const h
  have he₀ : homMk e₀ = homMk v₁ ≫ homMk e₀' := by
    have h := hSqEq (s := (boundary.ι (0 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ H)
      (t := e₀) (b' := e₀') (l := v₁) (r := Edge.id x)
      (by rw [hι₀]; rfl) (by rw [hι₁]; rfl)
      (by rw [hVert]; rfl) (by rw [hVert, hv2_eq0_1, hpt]; exact hConstEdge)
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at h
  have he₁ : homMk e₁ = homMk v₀ ≫ homMk e₁' := by
    have h := hSqEq (s := (boundary.ι (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ H)
      (t := e₁) (b' := e₁') (l := v₀) (r := Edge.id x)
      (by rw [hι₀]; rfl) (by rw [hι₁]; rfl)
      (by rw [hVert]; rfl) (by rw [hVert, hv2_eq1_1, hpt]; exact hConstEdge)
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at h
  have he₂ : homMk e₂ ≫ homMk v₁ = homMk v₀ ≫ homMk e₂' :=
    hSqEq (s := (boundary.ι (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ H)
      (t := e₂) (b' := e₂') (l := v₀) (r := v₁)
      (by rw [hι₀]; rfl) (by rw [hι₁]; rfl)
      (by rw [hVert, hv0_eq1]; rfl) (by rw [hVert, hv1_eq1]; rfl)
  rw [triangleLoop_eq g hg e₁ e₂ e₀ rfl rfl rfl, triangleLoop_eq g' hg' e₁' e₂' e₀' rfl rfl rfl]
  exact hAlg (homMk e₁) (homMk e₂) (homMk e₀) (homMk e₁') (homMk e₂') (homMk e₀')
    (homMk v₀) (homMk v₁) he₀ he₁ he₂

/-- The canonical loop homomorphism `π₁(K, x) ⟶ End_{ho(K)}(x)`. -/
private def loopOfPi1 {x : K _⦋0⦌} :
    SimplicialHomotopyGroup K 1 x → (HomotopyCategory.mk x ⟶ HomotopyCategory.mk x) :=
  SimplicialHomotopyGroup.sphereClassLift triangleLoop triangleLoop_homotopy

private theorem loopOfPi1_sphereClass {x : K _⦋0⦌} (g : (∂Δ[2] : SSet.{u}) ⟶ K)
    (hg : g.app (op ⦋0⦌) (boundaryLastVertex 1) = x) :
    loopOfPi1 (SimplicialHomotopyGroup.sphereClass g hg) = triangleLoop g hg :=
  SimplicialHomotopyGroup.sphereClassLift_sphereClass triangleLoop triangleLoop_homotopy g hg

private def ptSimplexEdge {x : K _⦋0⦌} (p : K.PtSimplex 1 x) : Edge x x :=
  Edge.mk (SSet.yonedaEquiv p.map)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, p.δ_map (1 : Fin 2), SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, p.δ_map (0 : Fin 2), SSet.yonedaEquiv_const])

private theorem loopOfPi1_mk {x : K _⦋0⦌} (p : K.PtSimplex 1 x) :
    loopOfPi1 (SimplicialHomotopyGroup.mk p) = homMk (ptSimplexEdge p) := by
  let : IsGroupoid K.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  obtain ⟨v, hv, hv'⟩ := SimplicialHomotopyGroup.exists_pointedSphereMap p
  have happ := SimplicialHomotopyGroup.pointedSphereMap_app v
  rw [← SimplicialHomotopyGroup.sphereClass_eq_mk happ hv hv', loopOfPi1_sphereClass]
  dsimp only [triangleLoop]
  have hConstEdge : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ K) = (Edge.id x).edge := by
    rw [← yonedaEquiv_symm_edge_id x, Equiv.apply_symm_apply]
  have h0 : boundary.ι (0 : Fin 3) ≫ SimplicialHomotopyGroup.pointedSphereMap v = SSet.const x :=
    hv' (0 : Fin 2)
  have h1 : boundary.ι (1 : Fin 3) ≫ SimplicialHomotopyGroup.pointedSphereMap v = SSet.const x :=
    hv' (1 : Fin 2)
  have h2 : boundary.ι (2 : Fin 3) ≫ SimplicialHomotopyGroup.pointedSphereMap v = p.map := hv
  have key : ∀ {a b : K _⦋0⦌} (ha : a = x) (hb : b = x)
      (e₁ : Edge a x) (e₂ : Edge a b) (e₀ : Edge b x),
      e₁.edge = (Edge.id x).edge → e₀.edge = (Edge.id x).edge →
      e₂.edge = (ptSimplexEdge p).edge →
      inv (homMk e₁) ≫ homMk e₂ ≫ homMk e₀ = homMk (ptSimplexEdge p) := by
    rintro _ _ rfl rfl e₁ e₂ e₀ he₁ he₀ he₂
    rw [Edge.ext he₁, Edge.ext he₀, Edge.ext he₂, HomotopyCategory.homMk_id,
      IsIso.inv_id, Category.id_comp, Category.comp_id]
  refine key ?_ ?_ _ _ _ ?_ ?_ ?_
  · change K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ _)) = x
    rw [h1, hConstEdge]; exact (Edge.id x).src_eq
  · change K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ _)) = x
    rw [h0, hConstEdge]; exact (Edge.id x).src_eq
  · change SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ _) = _
    rw [h1, hConstEdge]
  · change SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ _) = _
    rw [h0, hConstEdge]
  · change SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ _) = _
    rw [h2]; rfl

private theorem loopOfPi1_mul {x : K _⦋0⦌} (a b : SimplicialHomotopyGroup K 1 x) :
    loopOfPi1 (a * b) = loopOfPi1 a ≫ loopOfPi1 b := by
  obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
  obtain ⟨q, rfl⟩ := SimplicialHomotopyGroup.mk_surjective b
  obtain ⟨r, hr⟩ := SimplicialHomotopyGroup.mk_surjective
    (SimplicialHomotopyGroup.mk p * SimplicialHomotopyGroup.mk q)
  rw [← hr, loopOfPi1_mk, loopOfPi1_mk, loopOfPi1_mk]
  obtain ⟨m⟩ := (SimplicialHomotopyGroup.mk_mul_mk_eq_iff (p := p) (q := q) (r := r)).1 hr.symm
  have hc : Edge.CompStruct (ptSimplexEdge p) (ptSimplexEdge q) (ptSimplexEdge r) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv m.map)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv m.δ_succ_succ_map)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv m.δ_castSucc_castSucc_map)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv m.δ_succ_castSucc_map)
  exact (HomotopyCategory.homMk_comp_homMk hc).symm

private theorem loopOfPi1_injective {x : K _⦋0⦌} : Function.Injective (loopOfPi1 (K := K) (x := x)) := by
  intro a b hab
  obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
  obtain ⟨q, rfl⟩ := SimplicialHomotopyGroup.mk_surjective b
  rw [loopOfPi1_mk, loopOfPi1_mk] at hab
  have hComp : homMk (ptSimplexEdge p) ≫ homMk (Edge.id x) = homMk (ptSimplexEdge q) := by
    rw [HomotopyCategory.homMk_id, Category.comp_id, hab]
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq hComp
  rw [SimplicialHomotopyGroup.mk_eq_mk_iff']
  refine ⟨{
    map := SSet.yonedaEquiv.symm c.simplex
    δ_castSucc_castSucc_map := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      change SSet.yonedaEquiv.symm (K.δ (0 : Fin 3) c.simplex) = SSet.const x
      rw [c.d₀]
      exact yonedaEquiv_symm_edge_id x
    δ_succ_castSucc_map := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      change SSet.yonedaEquiv.symm (K.δ (1 : Fin 3) c.simplex) = q.map
      rw [c.d₁]; exact Equiv.symm_apply_apply SSet.yonedaEquiv q.map
    δ_succ_succ_map := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      change SSet.yonedaEquiv.symm (K.δ (2 : Fin 3) c.simplex) = p.map
      rw [c.d₂]; exact Equiv.symm_apply_apply SSet.yonedaEquiv p.map
    δ_map_of_lt := fun j hj ↦ by exact (Fin.not_lt_zero j hj).elim
    δ_map_of_gt := fun j hj ↦ by
      have : j.val < 3 := j.isLt
      have : (2 : ℕ) < j.val := hj
      omega }⟩

set_option maxHeartbeats 600000 in
/-- **Key `π₁` multiplication identity on `act2Base`:** for every Kan complex `K` and every
pointed map `G : act2Base ⟶ K`, the composite sphere `act2Sphere12 ≫ G` represents the product
of `act2Sphere1 ≫ G` and `act2Sphere2 ≫ G` in `SimplicialHomotopyGroup K 1 k₀`. -/
theorem sphereClass_act2_mul {x : K _⦋0⦌} (G : act2Base.{u} ⟶ K)
    (hG : G.app (op ⦋0⦌) act2BaseVertex = x) :
    have h1 : (act2Sphere1.{u} ≫ G).app (op ⦋0⦌) (boundaryLastVertex 1) = x := by
      change G.app (op ⦋0⦌) (act2Sphere1.app (op ⦋0⦌) (boundaryLastVertex 1)) = x; exact hG
    have h2 : (act2Sphere2.{u} ≫ G).app (op ⦋0⦌) (boundaryLastVertex 1) = x := by
      have hc := congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ G)) const_act2BaseVertex_eq_sphere2.{u}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const] at hc
      exact hc.symm.trans hG
    have h12 : (act2Sphere12.{u} ≫ G).app (op ⦋0⦌) (boundaryLastVertex 1) = x := by
      have hc := congrArg (fun φ ↦ SSet.yonedaEquiv (φ ≫ G)) const_act2BaseVertex_eq_sphere12.{u}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const] at hc
      exact hc.symm.trans hG
    SimplicialHomotopyGroup.sphereClass (act2Sphere12.{u} ≫ G) h12 =
      SimplicialHomotopyGroup.sphereClass (act2Sphere1.{u} ≫ G) h1 *
        SimplicialHomotopyGroup.sphereClass (act2Sphere2.{u} ≫ G) h2 := by
  intro h1 h2 h12
  let : IsGroupoid K.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  apply loopOfPi1_injective
  rw [loopOfPi1_mul, loopOfPi1_sphereClass, loopOfPi1_sphereClass, loopOfPi1_sphereClass]
  -- Compute the face restrictions of `act2Sphere1`, `act2Sphere2`, `act2Sphere12`.
  have hd2_12 : boundary.ι (2 : Fin 3) ≫ act2Sphere12.{u} = boundary.ι (2 : Fin 3) ≫ act2Sphere1.{u} := by
    obtain ⟨s, hs⟩ := boundary_ι_succ_factors_lower.{u} (1 : Fin 2)
    have hs' : s ≫ lowerSphere.{u} 0 = boundary.ι (2 : Fin 3) := hs
    rw [← hs', Category.assoc, Category.assoc, lowerSphere_comp_act2Sphere12]
  have hd1_12 : boundary.ι (1 : Fin 3) ≫ act2Sphere12.{u} = boundary.ι (1 : Fin 3) ≫ act2Sphere1.{u} := by
    obtain ⟨s, hs⟩ := boundary_ι_succ_factors_lower.{u} (0 : Fin 2)
    have hs' : s ≫ lowerSphere.{u} 0 = boundary.ι (1 : Fin 3) := hs
    rw [← hs', Category.assoc, Category.assoc, lowerSphere_comp_act2Sphere12]
  have hd0_12 : boundary.ι (0 : Fin 3) ≫ act2Sphere12.{u} = act2Inr.{u} :=
    upperSphere_comp_act2Sphere12
  have hd0_2 : boundary.ι (0 : Fin 3) ≫ act2Sphere2.{u} = act2Inr.{u} :=
    upperSphere_comp_act2Sphere2
  have hd1_2 : boundary.ι (1 : Fin 3) ≫ act2Sphere2.{u} = boundary.ι (0 : Fin 3) ≫ act2Sphere1.{u} := by
    rw [act2Sphere2, boundary_ι_one_comp_sphereToBigon_assoc, bigonInl_comp_bigonToAct2]
  have hd2_2 : boundary.ι (2 : Fin 3) ≫ act2Sphere2.{u} =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ boundary.ι (0 : Fin 3) ≫ act2Sphere1.{u} := by
    rw [act2Sphere2, boundary_ι_two_comp_sphereToBigon_assoc, bigonInl_comp_bigonToAct2]
  -- Reduce to pure groupoid algebra `e₁⁻¹ ≫ e₂ ≫ e' = (e₁⁻¹ ≫ e₂ ≫ e₀) ≫ (e₀⁻¹ ≫ 𝟙 ≫ e')`.
  let a := K.δ 1 (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ act2Sphere1 ≫ G))
  let b := K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere1 ≫ G))
  have h12_1 : SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ act2Sphere12 ≫ G) =
      SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ act2Sphere1 ≫ G) := by
    rw [← Category.assoc, hd1_12, Category.assoc]
  have h12_2 : SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ act2Sphere12 ≫ G) =
      SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ act2Sphere1 ≫ G) := by
    rw [← Category.assoc, hd2_12, Category.assoc]
  have h2_1 : SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ act2Sphere2 ≫ G) =
      SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere1 ≫ G) := by
    rw [← Category.assoc, hd1_2, Category.assoc]
  have h2_0 : SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere2 ≫ G) =
      SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere12 ≫ G) := by
    rw [← Category.assoc, ← Category.assoc, hd0_2, hd0_12]
  have hSrc_0 : K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere12 ≫ G)) = b := by
    change K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere12 ≫ G)) =
      K.δ 1 (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere1 ≫ G))
    rw [← Category.assoc, hd0_12, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2) ≫ boundary.ι (0 : Fin 3))]
    congr 1
    rw [Category.assoc (stdSimplex.δ (1 : Fin 2))]
    have h0 : (boundary.ι (1 : Fin 2) ≫ equatorUpper.{u} 0 : (Δ[0] : SSet.{u}) ⟶ Upper.{u} 0) =
        stdSimplex.δ (1 : Fin 2) := boundary.ι_ι (1 : Fin 2)
    rw [← h0, Category.assoc, ← pushout.condition, Category.assoc, Category.assoc]
  have hTgt_face : ∀ {g : (∂Δ[2] : SSet.{u}) ⟶ K}
      (hg : g.app (op ⦋0⦌) (boundaryLastVertex 1) = x) (j : Fin 2),
      K.δ 0 (SSet.yonedaEquiv (boundary.ι j.castSucc ≫ g)) = x := by
    intro g hg j
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hg]
    have h : (stdSimplex.δ (0 : Fin 2) ≫ boundary.ι j.castSucc : (Δ[0] : SSet.{u}) ⟶ ∂Δ[2]) =
        SSet.const (boundaryLastVertex 1) := by
      apply (cancel_mono (boundary 2).ι).1
      rw [Category.assoc, boundary.ι_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases j <;> fin_cases i <;> rfl
    rw [h, SSet.const_comp, SSet.yonedaEquiv_const]
  let e1 : Edge a x := Edge.mk (SSet.yonedaEquiv (boundary.ι (1 : Fin 3) ≫ act2Sphere1 ≫ G))
    rfl (hTgt_face h1 1)
  let e0 : Edge b x := Edge.mk (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere1 ≫ G))
    rfl (hTgt_face h1 0)
  let e' : Edge b x := Edge.mk (SSet.yonedaEquiv (boundary.ι (0 : Fin 3) ≫ act2Sphere12 ≫ G))
    hSrc_0 (hTgt_face h12 0)
  let e2 : Edge a b := (triangleFaceEdge (act2Sphere1 ≫ G) 2).ofEq
    (by
      dsimp only [a]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 3; apply (cancel_mono (boundary 2).ι).1
      rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    (by
      dsimp only [b]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
        ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 3; apply (cancel_mono (boundary 2).ι).1
      rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
  have hf2_edge : SSet.yonedaEquiv (boundary.ι (2 : Fin 3) ≫ act2Sphere2 ≫ G) = (Edge.id b).edge := by
    have hb0 : (boundary.ι (0 : Fin 3) ≫ act2Sphere1 ≫ G).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b := by
      dsimp only [b]
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex.δ_one_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const]
    rw [← Category.assoc, hd2_2, Category.assoc, Category.assoc, Category.assoc,
      SSet.const_comp, SSet.comp_const, hb0, ← yonedaEquiv_symm_edge_id b,
      Equiv.apply_symm_apply]
  rw [triangleLoop_eq (act2Sphere12 ≫ G) h12 e1 e2 e' h12_1.symm h12_2.symm rfl,
    triangleLoop_eq (act2Sphere1 ≫ G) h1 e1 e2 e0 rfl rfl rfl,
    triangleLoop_eq (act2Sphere2 ≫ G) h2 e0 (Edge.id b) e' h2_1.symm hf2_edge.symm h2_0.symm,
    HomotopyCategory.homMk_id, Category.id_comp, Category.assoc, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- **In `ho(pointSlice C y)`**, the cotensor map induced by `act2Sphere12` equals the product of
the cotensor maps induced by `act2Sphere1` and `act2Sphere2` under `sphereEvaluationGrpObj`. -/
theorem cotensorMap_act2Sphere12_eq_mul {C : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (Sphere.{u} 0) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hlim : IsLimitDiagram q)
    {p : simplicialJoin (Δ[0] : SSet.{u}) act2Base.{u} ⟶ C}
    (hp : simplicialJoinInr _ _ ≫ p = SSet.const y) (hplim : IsLimitDiagram p) :
    letI := sphereEvaluationGrpObj hq hlim
    have h1 : act2Sphere1.{u}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      dsimp only [act2Sphere1, act2BaseVertex]
    have h2 : act2Sphere2.{u}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      have hc := congrArg SSet.yonedaEquiv const_act2BaseVertex_eq_sphere2.{u}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact hc.symm
    have h12 : act2Sphere12.{u}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      have hc := congrArg SSet.yonedaEquiv const_act2BaseVertex_eq_sphere12.{u}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact hc.symm
    cotensorMap hp hq hlim act2Sphere12 h12 =
      lift (cotensorMap hp hq hlim act2Sphere1 h1) (cotensorMap hp hq hlim act2Sphere2 h2) ≫
        μ[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))] := by
  intro h1 h2 h12
  let := sphereEvaluationGrpObj hq hlim
  obtain ⟨G, hG, hId⟩ := exists_cotensorClass_eq hp hplim
    (𝟙 (HomotopyCategory.mk (cotensorEvaluation p hp act2BaseVertex)))
  rw [← Category.id_comp (cotensorMap hp hq hlim act2Sphere12 h12),
    ← Category.id_comp (lift _ _ ≫ μ[_]), ← hId, comp_lift_assoc,
    cotensorClass_comp_cotensorMap hp hplim, cotensorClass_comp_cotensorMap hp hplim,
    cotensorClass_comp_cotensorMap hp hplim, ← Hom.mul_def,
    ← sphereEvaluationHom_sphereClass_eq_cotensorClass,
    ← sphereEvaluationHom_sphereClass_eq_cotensorClass,
    ← sphereEvaluationHom_sphereClass_eq_cotensorClass,
    ← sphereEvaluationHom_mul, sphereClass_act2_mul G hG]

end DegreeOneLoopHom

/-! ### Section 3: Group-action structures in `ho(E)` and `Disc(E)` -/

section GroupActionStructures

/-- A degree-0 group action in `ho(E)` extending `PointedDegreeZeroAction δ₁ i₀`:
equips `G = f^* π₁(g)` with a `GrpObj` structure (with unit `G.point`), records the product
isomorphism `action.prodObj ≅ G ⊗ F`, and proves the right-action multiplication law
`act(g₁ * g₂, x) = act(g₂, act(g₁, x))` matching `act(g, pt_F) = δ₁(g)`.
The inverted action `leftActHom := (ι[G] ▷ F) ≫ actHom` then satisfies the exact left-action
associativity law `(g₁ * g₂) · x = g₁ · (g₂ · x)` (`left_mul_law`). -/
structure PointedDegreeZeroGroupAction {E : SSet.{u}} [E.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    {t : E _⦋0⦌} {G F D : PointedVertex E t}
    (δ₁ : PointedMorphism G F) (i₀ : PointedMorphism F D) where
  action : PointedDegreeZeroAction δ₁ i₀
  grpObj : GrpObj (HomotopyCategory.mk G.obj)
  unit_eq : letI := grpObj; homMk G.point = toUnit _ ≫ η[HomotopyCategory.mk G.obj]
  prodIso : HomotopyCategory.mk action.prodObj ≅
    HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj
  prodIso_fst : prodIso.hom ≫ fst _ _ = homMk action.prG
  prodIso_snd : prodIso.hom ≫ snd _ _ = homMk action.prF
  right_mul_law :
    letI := grpObj
    let actHom : HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj ⟶
        HomotopyCategory.mk F.obj := prodIso.inv ≫ homMk action.act
    (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ actHom =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) ≫ actHom

namespace PointedDegreeZeroGroupAction

variable {E : SSet.{u}} [E.Quasicategory] [CartesianMonoidalCategory E.HomotopyCategory]
  {t : E _⦋0⦌} {G F D : PointedVertex E t}
  {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
  (A : PointedDegreeZeroGroupAction δ₁ i₀)

/-- The action morphism `G ⊗ F ⟶ F` in `ho(E)` (right action of `(G, μ)` on `F`). -/
def actHom :
    HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj ⟶ HomotopyCategory.mk F.obj :=
  A.prodIso.inv ≫ homMk A.action.act

/-- The left-action morphism `leftAct(g, x) := act(g⁻¹, x) : G ⊗ F ⟶ F` in `ho(E)`. -/
def leftActHom :
    HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj ⟶ HomotopyCategory.mk F.obj :=
  letI := A.grpObj
  (ι[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.actHom

/-- Right-action unit law in monoidal form: `(λ_ F).inv ≫ (η[G] ▷ F) ≫ actHom = 𝟙 F`. -/
theorem right_unit_law :
    letI := A.grpObj
    (λ_ (HomotopyCategory.mk F.obj)).inv ≫
      (η[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.actHom = 𝟙 _ := by
  let := A.grpObj
  obtain ⟨u₀, hu⟩ := exists_edge_of_homotopyCategory_hom
    ((λ_ (HomotopyCategory.mk F.obj)).inv ≫
      (η[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.prodIso.inv)
  let u : Edge F.obj A.action.prodObj := u₀
  have hu' : homMk u = (λ_ (HomotopyCategory.mk F.obj)).inv ≫
      (η[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.prodIso.inv := hu
  have huG : homMk u ≫ homMk A.action.prG = homMk A.action.toTermF ≫ homMk G.point := by
    rw [hu', Category.assoc, Category.assoc, ← A.prodIso_fst,
      Iso.inv_hom_id_assoc, whiskerRight_fst, A.unit_eq, ← Category.assoc, ← Category.assoc]
    congr 1; exact toUnit_unique _ _
  have huF : homMk u ≫ homMk A.action.prF = 𝟙 _ := by
    rw [hu', Category.assoc, Category.assoc, ← A.prodIso_snd,
      Iso.inv_hom_id_assoc, whiskerRight_snd, leftUnitor_inv_snd]
  have hAct := A.action.unit_law u huG huF
  rw [hu', Category.assoc, Category.assoc] at hAct
  exact hAct

/-- **Left-action unit law:** `(λ_ F).inv ≫ (η[G] ▷ F) ≫ leftActHom = 𝟙 F`. -/
theorem left_unit_law :
    letI := A.grpObj
    (λ_ (HomotopyCategory.mk F.obj)).inv ≫
      (η[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.leftActHom = 𝟙 _ := by
  let := A.grpObj
  have hInvOne : η[HomotopyCategory.mk G.obj] ≫ ι[HomotopyCategory.mk G.obj] =
      η[HomotopyCategory.mk G.obj] := by
    have h := (inv_one : (1 : (𝟙_ E.HomotopyCategory) ⟶ HomotopyCategory.mk G.obj)⁻¹ = 1)
    simpa only [Hom.inv_def, Hom.one_def, toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp] using h
  rw [leftActHom, ← Category.assoc (η[_] ▷ _), ← comp_whiskerRight, hInvOne]
  exact A.right_unit_law

/-- **Exact left-action multiplication / associativity law `(g₁ * g₂) · x = g₁ · (g₂ · x)`**
as a commutative diagram in `ho(E)`. -/
theorem left_mul_law :
    letI := A.grpObj
    (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.leftActHom =
      (α_ (HomotopyCategory.mk G.obj) (HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj)).hom ≫
        (HomotopyCategory.mk G.obj ◁ A.leftActHom) ≫ A.leftActHom := by
  let := A.grpObj
  have hMulInv : μ[HomotopyCategory.mk G.obj] ≫ ι[HomotopyCategory.mk G.obj] =
      lift (snd _ _ ≫ ι[HomotopyCategory.mk G.obj]) (fst _ _ ≫ ι[HomotopyCategory.mk G.obj]) ≫
        μ[HomotopyCategory.mk G.obj] := by
    have h := mul_inv_rev (fst (HomotopyCategory.mk G.obj) (HomotopyCategory.mk G.obj))
      (snd (HomotopyCategory.mk G.obj) (HomotopyCategory.mk G.obj))
    simpa only [Hom.inv_def, Hom.mul_def, lift_fst_snd, Category.id_comp] using h
  have hLift : ∀ {Z : E.HomotopyCategory} (g : Z ⟶ HomotopyCategory.mk G.obj)
      (x : Z ⟶ HomotopyCategory.mk F.obj),
      lift g x ≫ A.leftActHom = lift (g ≫ ι[HomotopyCategory.mk G.obj]) x ≫ A.actHom := by
    intro Z g x
    rw [leftActHom, ← Category.assoc, lift_whiskerRight]
  have hRight : (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.actHom =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) ≫ A.actHom :=
    A.right_mul_law
  conv_lhs => rw [leftActHom]
  rw [← Category.assoc, ← comp_whiskerRight, hMulInv, comp_whiskerRight, Category.assoc, hRight]
  have h1 : (lift (snd _ _ ≫ ι[HomotopyCategory.mk G.obj])
        (fst _ _ ≫ ι[HomotopyCategory.mk G.obj]) ▷ HomotopyCategory.mk F.obj) ≫
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) =
      lift (fst _ _ ≫ fst _ _ ≫ ι[HomotopyCategory.mk G.obj])
        (lift (fst _ _ ≫ snd _ _ ≫ ι[HomotopyCategory.mk G.obj]) (snd _ _) ≫ A.actHom) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, lift_snd, whiskerRight_fst_assoc]
    · simp only [Category.assoc, lift_snd]
      rw [← Category.assoc (_ ▷ _)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc]
      · simp only [Category.assoc, lift_snd, whiskerRight_snd]
  rw [← Category.assoc, h1]
  have h2 : (α_ (HomotopyCategory.mk G.obj) (HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj)).hom ≫
      (HomotopyCategory.mk G.obj ◁ A.leftActHom) =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ A.leftActHom) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      rw [← Category.assoc ((α_ _ _ _).hom)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, associator_hom_snd_fst, lift_fst]
      · simp only [Category.assoc, associator_hom_snd_snd, lift_snd]
  rw [← Category.assoc ((α_ _ _ _).hom), h2, hLift, hLift]
  simp only [Category.assoc]

/-- `i₀`-invariance of `leftActHom`. -/
theorem left_inv_law :
    A.leftActHom ≫ homMk i₀.edge = snd _ _ ≫ homMk i₀.edge := by
  let := A.grpObj
  rw [leftActHom, Category.assoc, actHom, Category.assoc, A.action.inv_law,
    ← A.prodIso_snd, ← Category.assoc A.prodIso.inv, Iso.inv_hom_id_assoc, whiskerRight_snd_assoc]

/-- Compatibility of `leftActHom` with `δ₁` and group inversion: `leftAct(g, pt_F) = δ₁(g⁻¹)`. -/
theorem left_delta_inv_law (ht : IsFinal E t) :
    letI := A.grpObj
    lift (𝟙 (HomotopyCategory.mk G.obj)) (homMk A.action.toTermG ≫ homMk F.point) ≫ A.leftActHom =
      ι[HomotopyCategory.mk G.obj] ≫ homMk δ₁.edge := by
  let := A.grpObj
  have hTerm := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
  obtain ⟨u₀, hu⟩ := exists_edge_of_homotopyCategory_hom
    (lift (𝟙 (HomotopyCategory.mk G.obj)) (homMk A.action.toTermG ≫ homMk F.point) ≫ A.prodIso.inv)
  let u : Edge G.obj A.action.prodObj := u₀
  have hu' : homMk u = lift (𝟙 (HomotopyCategory.mk G.obj))
      (homMk A.action.toTermG ≫ homMk F.point) ≫ A.prodIso.inv := hu
  have huG : homMk u ≫ homMk A.action.prG = 𝟙 _ := by
    rw [hu', Category.assoc, ← A.prodIso_fst, Iso.inv_hom_id_assoc, lift_fst]
  have huF : homMk u ≫ homMk A.action.prF = homMk A.action.toTermG ≫ homMk F.point := by
    rw [hu', Category.assoc, ← A.prodIso_snd, Iso.inv_hom_id_assoc, lift_snd]
  have hDelta := A.action.delta_law u huG huF
  rw [leftActHom, ← Category.assoc, lift_whiskerRight, Category.id_comp]
  have hEq : lift (ι[HomotopyCategory.mk G.obj]) (homMk A.action.toTermG ≫ homMk F.point) =
      ι[HomotopyCategory.mk G.obj] ≫
        lift (𝟙 (HomotopyCategory.mk G.obj)) (homMk A.action.toTermG ≫ homMk F.point) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd]
      rw [← Category.assoc]
      congr 1; exact hTerm.hom_ext _ _
  rw [hEq, Category.assoc]
  have hDelta' : lift (𝟙 (HomotopyCategory.mk G.obj)) (homMk A.action.toTermG ≫ homMk F.point) ≫
      A.actHom = homMk δ₁.edge := by
    rw [actHom, ← Category.assoc, ← hu']; exact hDelta
  rw [hDelta']

end PointedDegreeZeroGroupAction

/-- Ordinary-topos (`discreteObjectsCategory E = Disc(E)`) formulation of a degree-0 group action
of `G = f^* π₁(g)` on `F = π₀(f)` over `i₀ : F ⟶ D` with boundary `δ₁ : G ⟶ F` and orbit exactness
(`CategoryTheory.EffectiveEpi`). -/
structure PointedDegreeZeroGroupActionInDisc {E : SSet.{u}} [E.Quasicategory]
    [CartesianMonoidalCategory (discreteObjectsCategory E)]
    {t : E _⦋0⦌} {G F D : PointedVertex E t}
    (δ₁ : PointedMorphism G F) (i₀ : PointedMorphism F D)
    (ht : IsTruncatedObject 0 t) (hG : IsTruncatedObject 0 G.obj)
    (hF : IsTruncatedObject 0 F.obj) (hD : IsTruncatedObject 0 D.obj) where
  action : PointedDegreeZeroActionInDisc δ₁ i₀ ht hG hF hD
  grpObj :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    GrpObj (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)
  unit_eq :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    letI := grpObj
    homMk (discreteEdgeOf G.point ht hG) =
      toUnit _ ≫ η[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)]
  prodIso :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (HomotopyCategory.mk (discreteObj action.isTruncProd) : discreteObjectsCategory E) ≅
      (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E) ⊗
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)
  prodIso_fst :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    prodIso.hom ≫ fst _ _ = homMk (discreteEdgeOf action.prG action.isTruncProd hG)
  prodIso_snd :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    prodIso.hom ≫ snd _ _ = homMk (discreteEdgeOf action.prF action.isTruncProd hF)
  right_mul_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    letI := grpObj
    let actHom :
        (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E) ⊗
          (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) ⟶
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) :=
      prodIso.inv ≫ homMk (discreteEdgeOf action.act action.isTruncProd hF)
    (μ[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫ actHom =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) ≫ actHom

namespace PointedDegreeZeroGroupActionInDisc

variable {E : SSet.{u}} [E.Quasicategory]
  [CartesianMonoidalCategory (discreteObjectsCategory E)]
  {t : E _⦋0⦌} {G F D : PointedVertex E t}
  {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
  {ht : IsTruncatedObject 0 t} {hG : IsTruncatedObject 0 G.obj}
  {hF : IsTruncatedObject 0 F.obj} {hD : IsTruncatedObject 0 D.obj}
  (A : PointedDegreeZeroGroupActionInDisc δ₁ i₀ ht hG hF hD)

/-- The right-action morphism `G ⊗ F ⟶ F` in `Disc(E)`. -/
def actHom :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E) ⊗
      (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) ⟶
    (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) :=
  letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  A.prodIso.inv ≫ homMk (discreteEdgeOf A.action.act A.action.isTruncProd hF)

/-- The left-action morphism `leftAct(g, x) := act(g⁻¹, x) : G ⊗ F ⟶ F` in `Disc(E)`. -/
def leftActHom :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E) ⊗
      (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) ⟶
    (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) :=
  letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  letI := A.grpObj
  (ι[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
    (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫ A.actHom

/-- Right-action unit law in `Disc(E)`. -/
theorem right_unit_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    letI := A.grpObj
    (λ_ (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)).inv ≫
      (η[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫ A.actHom = 𝟙 _ := by
  let : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let := A.grpObj
  have h := A.action.unit_law
    ((λ_ (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)).inv ≫
      (η[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫ A.prodIso.inv)
    (by
      rw [Category.assoc, Category.assoc, ← A.prodIso_fst,
        Iso.inv_hom_id_assoc, whiskerRight_fst, A.unit_eq, ← Category.assoc, ← Category.assoc]
      congr 1; exact toUnit_unique _ _)
    (by
      rw [Category.assoc, Category.assoc, ← A.prodIso_snd,
        Iso.inv_hom_id_assoc, whiskerRight_snd, leftUnitor_inv_snd])
  rw [Category.assoc, Category.assoc] at h
  exact h

/-- **Left-action unit law in `Disc(E)`.** -/
theorem left_unit_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    letI := A.grpObj
    (λ_ (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)).inv ≫
      (η[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫ A.leftActHom = 𝟙 _ := by
  let : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let := A.grpObj
  have hInvOne :
      η[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ≫
        ι[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] =
      η[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] := by
    have h := (inv_one :
      (1 : (𝟙_ (discreteObjectsCategory E)) ⟶
        (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E))⁻¹ = 1)
    simpa only [Hom.inv_def, Hom.one_def, toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp] using h
  rw [leftActHom, ← Category.assoc (η[_] ▷ _), ← comp_whiskerRight, hInvOne]
  exact A.right_unit_law

/-- **Exact left-action multiplication / associativity law `(g₁ * g₂) · x = g₁ · (g₂ · x)`**
as a commutative diagram of morphisms in the ordinary topos `Disc(E)`. -/
theorem left_mul_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    letI := A.grpObj
    (μ[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
        (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫ A.leftActHom =
      (α_ (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)
          (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)
          (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)).hom ≫
        ((HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E) ◁ A.leftActHom) ≫
          A.leftActHom := by
  let : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let := A.grpObj
  let Gd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj hG)
  let Fd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj hF)
  have hMulInv : μ[Gd] ≫ ι[Gd] = lift (snd Gd Gd ≫ ι[Gd]) (fst Gd Gd ≫ ι[Gd]) ≫ μ[Gd] := by
    have h := mul_inv_rev (fst Gd Gd) (snd Gd Gd)
    simpa only [Hom.inv_def, Hom.mul_def, lift_fst_snd, Category.id_comp] using h
  have hLift : ∀ {Z : discreteObjectsCategory E} (g : Z ⟶ Gd) (x : Z ⟶ Fd),
      lift g x ≫ A.leftActHom = lift (g ≫ ι[Gd]) x ≫ A.actHom := by
    intro Z g x
    rw [leftActHom, ← Category.assoc, lift_whiskerRight]
  have hRight : (μ[Gd] ▷ Fd) ≫ A.actHom =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) ≫ A.actHom :=
    A.right_mul_law
  change (μ[Gd] ▷ Fd) ≫ A.leftActHom = (α_ Gd Gd Fd).hom ≫ (Gd ◁ A.leftActHom) ≫ A.leftActHom
  conv_lhs => rw [leftActHom]
  change (μ[Gd] ▷ Fd) ≫ (ι[Gd] ▷ Fd) ≫ A.actHom = _
  rw [← Category.assoc, ← comp_whiskerRight, hMulInv, comp_whiskerRight, Category.assoc, hRight]
  have h1 : (lift (snd Gd Gd ≫ ι[Gd]) (fst Gd Gd ≫ ι[Gd]) ▷ Fd) ≫
      lift (fst (Gd ⊗ Gd) Fd ≫ snd Gd Gd)
        (lift (fst (Gd ⊗ Gd) Fd ≫ fst Gd Gd) (snd (Gd ⊗ Gd) Fd) ≫ A.actHom) =
      lift (fst (Gd ⊗ Gd) Fd ≫ fst Gd Gd ≫ ι[Gd])
        (lift (fst (Gd ⊗ Gd) Fd ≫ snd Gd Gd ≫ ι[Gd]) (snd (Gd ⊗ Gd) Fd) ≫ A.actHom) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, lift_snd, whiskerRight_fst_assoc]
    · simp only [Category.assoc, lift_snd]
      rw [← Category.assoc (_ ▷ Fd)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc]
      · simp only [Category.assoc, lift_snd, whiskerRight_snd]
  rw [← Category.assoc, h1]
  have h2 : (α_ Gd Gd Fd).hom ≫ (Gd ◁ A.leftActHom) =
      lift (fst (Gd ⊗ Gd) Fd ≫ fst Gd Gd)
        (lift (fst (Gd ⊗ Gd) Fd ≫ snd Gd Gd) (snd (Gd ⊗ Gd) Fd) ≫ A.leftActHom) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      rw [← Category.assoc ((α_ Gd Gd Fd).hom)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, associator_hom_snd_fst, lift_fst]
      · simp only [Category.assoc, associator_hom_snd_snd, lift_snd]
  rw [← Category.assoc ((α_ Gd Gd Fd).hom), h2, hLift, hLift]
  simp only [Category.assoc]

/-- `i₀`-invariance of `leftActHom` in `Disc(E)`. -/
theorem left_inv_law :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    A.leftActHom ≫ homMk (discreteEdgeOf i₀.edge hF hD) =
      snd _ _ ≫ homMk (discreteEdgeOf i₀.edge hF hD) := by
  let : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let := A.grpObj
  rw [leftActHom, Category.assoc, actHom, Category.assoc, A.action.inv_law,
    ← A.prodIso_snd, ← Category.assoc A.prodIso.inv, Iso.inv_hom_id_assoc, whiskerRight_snd_assoc]

/-- Effective-epimorphism orbit map for `leftActHom` in `Disc(E)`. -/
theorem left_orbit_effectiveEpi :
    letI : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    letI := A.grpObj
    let leftOrbit :
        (HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E) ⊗
          (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E) ⟶
        (HomotopyCategory.mk (discreteObj A.action.isTruncPair) : discreteObjectsCategory E) :=
      (ι[(HomotopyCategory.mk (discreteObj hG) : discreteObjectsCategory E)] ▷
          (HomotopyCategory.mk (discreteObj hF) : discreteObjectsCategory E)) ≫
        A.prodIso.inv ≫ homMk (discreteEdgeOf A.action.orbitMap A.action.isTruncProd A.action.isTruncPair)
    leftOrbit ≫ homMk (discreteEdgeOf A.action.pairFst A.action.isTruncPair hF) = snd _ _ ∧
    leftOrbit ≫ homMk (discreteEdgeOf A.action.pairSnd A.action.isTruncPair hF) = A.leftActHom ∧
    EffectiveEpi leftOrbit := by
  let : (truncatedObjects 0 E : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let := A.grpObj
  let Gd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj hG)
  let Fd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj hF)
  refine ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, A.action.orbitMap_fst, ← A.prodIso_snd,
      Iso.inv_hom_id_assoc, whiskerRight_snd]
  · rw [Category.assoc, Category.assoc, A.action.orbitMap_snd]; rfl
  · have hInvIso : IsIso ι[Gd] := ⟨ι[Gd], by
      have h := inv_inv (𝟙 Gd)
      simpa only [Hom.inv_def, Category.id_comp] using h, by
      have h := inv_inv (𝟙 Gd)
      simpa only [Hom.inv_def, Category.id_comp] using h⟩
    have : IsIso ((ι[Gd] ▷ Fd) ≫ A.prodIso.inv) := inferInstance
    let eIso := asIso ((ι[Gd] ▷ Fd) ≫ A.prodIso.inv)
    let fEpi := homMk (discreteEdgeOf A.action.orbitMap A.action.isTruncProd A.action.isTruncPair)
    have : EffectiveEpi fEpi := A.action.orbit_effectiveEpi
    rw [← Category.assoc]
    exact ⟨⟨{
      desc := fun {W} φ h ↦
        EffectiveEpi.desc fEpi (eIso.inv ≫ φ) (fun u v h' ↦ by
          have := h (u ≫ eIso.inv) (v ≫ eIso.inv) (by
            change (u ≫ eIso.inv) ≫ eIso.hom ≫ fEpi = (v ≫ eIso.inv) ≫ eIso.hom ≫ fEpi
            simp [Category.assoc, h'])
          simpa [Category.assoc] using this)
      fac := fun {W} φ h ↦ by
        rw [Category.assoc]
        change eIso.hom ≫ fEpi ≫ EffectiveEpi.desc fEpi (eIso.inv ≫ φ) _ = φ
        rw [EffectiveEpi.fac, Iso.hom_inv_id_assoc]
      uniq := fun {W} φ h m hm ↦
        EffectiveEpi.uniq fEpi (eIso.inv ≫ φ) _ _ (by
          rw [Iso.eq_inv_comp]; rw [Category.assoc] at hm; exact hm) }⟩⟩

end PointedDegreeZeroGroupActionInDisc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Convert a `PointedDegreeZeroGroupAction` between `0`-truncated objects in an ∞-topos `E`
into a `PointedDegreeZeroGroupActionInDisc` in the ordinary topos `discreteObjectsCategory E`. -/
def PointedDegreeZeroGroupAction.toDisc {E : SSet.{u + 1}} [E.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory E)]
    (hE : IsInfinityTopos.{u, u + 1} E) {t : E _⦋0⦌} (ht : IsFinal E t)
    {G F D : PointedVertex E t} {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
    (A : PointedDegreeZeroGroupAction δ₁ i₀)
    (hG : IsTruncatedObject 0 G.obj) (hF : IsTruncatedObject 0 F.obj)
    (hD : IsTruncatedObject 0 D.obj) :
    PointedDegreeZeroGroupActionInDisc δ₁ i₀ (isTruncatedObject_zero_of_isFinal ht) hG hF hD := by
  let : (truncatedObjects 0 E : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  letI : GrpObj (HomotopyCategory.mk (discreteObj hG).val) := A.grpObj
  let Ad := A.action.toDisc hE ht hG hF hD
  let Gd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj hG)
  let Fd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj hF)
  let Pd : discreteObjectsCategory E := HomotopyCategory.mk (discreteObj Ad.isTruncProd)
  let Td : discreteObjectsCategory E :=
    HomotopyCategory.mk (discreteObj (isTruncatedObject_zero_of_isFinal ht))
  have hGd := existsUnique_grpObj_discreteObjectsCategory (discreteObj hG)
  let grpD : GrpObj Gd := hGd.exists.choose
  have hMulVal : ∀ {Z : discreteObjectsCategory E} (a b : Z ⟶ Gd),
      letI := grpD
      discreteHomVal (a * b) = discreteHomVal a * discreteHomVal b :=
    hGd.exists.choose_spec
  letI := grpD
  let I := mapHomotopyCategory (truncatedObjects 0 E).ι
  have hFF : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 E)).ordinary
  let ff := hFF.some
  -- Build `prodIso : Pd ≅ Gd ⊗ Fd` in `Disc(E)` using `Ad.prodIsPullback`.
  have hTermD : IsTerminal Td := by
    refine IsTerminal.ofUniqueHom (fun Z ↦ ?_) (fun Z m ↦ ?_)
    · have hTermE := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
      exact ff.preimage (hTermE.from (I.obj Z))
    · have hTermE := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
      apply ff.map_injective
      exact hTermE.hom_ext _ _
  let pHom : Pd ⟶ Gd ⊗ Fd :=
    lift (homMk (discreteEdgeOf Ad.prG Ad.isTruncProd hG))
      (homMk (discreteEdgeOf Ad.prF Ad.isTruncProd hF))
  let pInv : Gd ⊗ Fd ⟶ Pd :=
    Ad.prodIsPullback.lift (fst Gd Fd) (snd Gd Fd) (hTermD.hom_ext _ _)
  have hpInvFst : pInv ≫ homMk (discreteEdgeOf Ad.prG Ad.isTruncProd hG) = fst Gd Fd :=
    Ad.prodIsPullback.lift_fst _ _ _
  have hpInvSnd : pInv ≫ homMk (discreteEdgeOf Ad.prF Ad.isTruncProd hF) = snd Gd Fd :=
    Ad.prodIsPullback.lift_snd _ _ _
  let prodIsoD : Pd ≅ Gd ⊗ Fd :=
    { hom := pHom
      inv := pInv
      hom_inv_id := Ad.prodIsPullback.hom_ext
        (by rw [Category.assoc, hpInvFst, lift_fst, Category.id_comp])
        (by rw [Category.assoc, hpInvSnd, lift_snd, Category.id_comp])
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, hpInvFst, Category.id_comp]
        · rw [Category.assoc, lift_snd, hpInvSnd, Category.id_comp] }
  -- Compare `I.map actHomD` with `A.actHom` via the product comparison `I(Gd ⊗ Fd) ⟶ G ⊗ F`.
  have hIAct : ∀ {Z : discreteObjectsCategory E} (g : Z ⟶ Gd) (x : Z ⟶ Fd),
      (I.map (lift g x ≫ prodIsoD.inv ≫ homMk (discreteEdgeOf Ad.act Ad.isTruncProd hF)) :
        I.obj Z ⟶ HomotopyCategory.mk F.obj) =
        lift (I.map g : I.obj Z ⟶ HomotopyCategory.mk G.obj)
          (I.map x : I.obj Z ⟶ HomotopyCategory.mk F.obj) ≫ A.actHom := by
    intro Z g x
    let gE : I.obj Z ⟶ HomotopyCategory.mk G.obj := I.map g
    let xE : I.obj Z ⟶ HomotopyCategory.mk F.obj := I.map x
    have hProd : (I.map (lift g x ≫ prodIsoD.inv) : I.obj Z ⟶ HomotopyCategory.mk A.action.prodObj) =
        lift gE xE ≫ A.prodIso.inv := by
      apply (cancel_mono A.prodIso.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, A.prodIso_fst, lift_fst]
        have h := congrArg I.map (show (lift g x ≫ prodIsoD.inv) ≫
            homMk (discreteEdgeOf Ad.prG Ad.isTruncProd hG) = g by
          rw [Category.assoc, hpInvFst, lift_fst])
        rw [I.map_comp] at h
        change (I.map (lift g x ≫ prodIsoD.inv) : I.obj Z ⟶ HomotopyCategory.mk A.action.prodObj) ≫
            (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.action.prG _ hG)) = gE at h
        rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h
      · rw [Category.assoc, A.prodIso_snd, lift_snd]
        have h := congrArg I.map (show (lift g x ≫ prodIsoD.inv) ≫
            homMk (discreteEdgeOf Ad.prF Ad.isTruncProd hF) = x by
          rw [Category.assoc, hpInvSnd, lift_snd])
        rw [I.map_comp] at h
        change (I.map (lift g x ≫ prodIsoD.inv) : I.obj Z ⟶ HomotopyCategory.mk A.action.prodObj) ≫
            (mapHomotopyCategory (truncatedObjects 0 E).ι).map
              (homMk (discreteEdgeOf A.action.prF _ hF)) = xE at h
        rwa [mapHomotopyCategory_ι_homMk_discreteEdgeOf] at h
    have hComp : (I.map (lift g x ≫ prodIsoD.inv ≫ homMk (discreteEdgeOf Ad.act Ad.isTruncProd hF)) :
          I.obj Z ⟶ HomotopyCategory.mk F.obj) =
        (I.map (lift g x ≫ prodIsoD.inv) : I.obj Z ⟶ HomotopyCategory.mk A.action.prodObj) ≫
          homMk A.action.act := by
      rw [← Category.assoc, I.map_comp]
      change _ ≫ (mapHomotopyCategory (truncatedObjects 0 E).ι).map
        (homMk (discreteEdgeOf A.action.act _ hF)) = _
      rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf]
    rw [hComp, hProd, Category.assoc]
    rfl
  refine
    { action := Ad
      grpObj := grpD
      unit_eq := eq_unit_of_discreteHomVal_eq hMulVal
        (homMk (discreteEdgeOf G.point (isTruncatedObject_zero_of_isFinal ht) hG))
        A.unit_eq (mapHomotopyCategory_ι_homMk_discreteEdgeOf G.point _ hG)
      prodIso := prodIsoD
      prodIso_fst := lift_fst _ _
      prodIso_snd := lift_snd _ _
      right_mul_law := by
        apply ff.map_injective
        let : GrpObj (HomotopyCategory.mk G.obj) := A.grpObj
        let actD : Gd ⊗ Fd ⟶ Fd := prodIsoD.inv ≫ homMk (discreteEdgeOf Ad.act Ad.isTruncProd hF)
        let p₁ : (Gd ⊗ Gd) ⊗ Fd ⟶ Gd := fst (Gd ⊗ Gd) Fd ≫ fst Gd Gd
        let p₂ : (Gd ⊗ Gd) ⊗ Fd ⟶ Gd := fst (Gd ⊗ Gd) Fd ≫ snd Gd Gd
        let p₃ : (Gd ⊗ Gd) ⊗ Fd ⟶ Fd := snd (Gd ⊗ Gd) Fd
        let q₁ : I.obj ((Gd ⊗ Gd) ⊗ Fd) ⟶ HomotopyCategory.mk G.obj := I.map p₁
        let q₂ : I.obj ((Gd ⊗ Gd) ⊗ Fd) ⟶ HomotopyCategory.mk G.obj := I.map p₂
        let q₃ : I.obj ((Gd ⊗ Gd) ⊗ Fd) ⟶ HomotopyCategory.mk F.obj := I.map p₃
        have hLHS : (μ[Gd] ▷ Fd) ≫ actD = lift (p₁ * p₂) p₃ ≫ actD := by
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · simp only [whiskerRight_fst, lift_fst, Hom.mul_def, p₁, p₂]
            rw [← comp_lift_assoc, lift_fst_snd, Category.id_comp]
          · simp only [whiskerRight_snd, lift_snd, p₃]
        have hRHS : lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actD) ≫ actD =
            lift p₂ (lift p₁ p₃ ≫ actD) ≫ actD := rfl
        change (I.map ((μ[Gd] ▷ Fd) ≫ actD) : I.obj _ ⟶ HomotopyCategory.mk F.obj) =
          I.map (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actD) ≫ actD)
        rw [hLHS, hRHS, hIAct, hIAct, hIAct]
        have hMulI : (I.map (p₁ * p₂) : I.obj _ ⟶ HomotopyCategory.mk G.obj) = q₁ * q₂ :=
          hMulVal p₁ p₂
        rw [hMulI, Hom.mul_def]
        have hA : (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.actHom =
            lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) ≫ A.actHom :=
          A.right_mul_law
        have hRight := congrArg (lift (lift q₁ q₂) q₃ ≫ ·) hA
        have hL' : lift (lift q₁ q₂) q₃ ≫
            (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) =
            lift (lift q₁ q₂ ≫ μ[HomotopyCategory.mk G.obj]) q₃ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have hR' : lift (lift q₁ q₂) q₃ ≫
            lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) =
            lift q₂ (lift q₁ q₃ ≫ A.actHom) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd]
            rw [← Category.assoc]
            refine congrArg (· ≫ A.actHom) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hL', ← Category.assoc, hR'] at hRight
        exact hRight }

/-- Transport a `GrpObj` structure across an isomorphism in any `CartesianMonoidalCategory`. -/
private theorem existsUnique_grpObj_of_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B : C} [GrpObj A] (e : A ≅ B) :
    ∃! G : GrpObj B, letI := G; IsMonHom e.hom := by
  refine existsUnique_grpObj_isMonHom
    (fun r₁ r₂ h ↦ (cancel_epi e.hom).1 h)
    ⟨e.inv ≫ ι[A] ≫ e.hom, by rw [Iso.hom_inv_id_assoc]⟩
    ⟨fun r₁ r₂ h ↦ (cancel_epi (e.hom ⊗ₘ e.hom)).1 h,
      fun r ↦ ⟨(e.inv ⊗ₘ e.inv) ≫ r, by
        dsimp only
        rw [← Category.assoc, tensorHom_comp_tensorHom,
          e.hom_inv_id, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]⟩⟩
    (fun r₁ r₂ h ↦ (cancel_epi ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom)).1 h)

set_option maxHeartbeats 800000 in
/-- Transport a `PointedDegreeZeroGroupAction` forward along a categorical equivalence
`Φ : E ⟶ E'` between ∞-topoi. -/
def PointedDegreeZeroGroupAction.map_of_isCategoricalEquivalence
    {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    [CartesianMonoidalCategory E'.HomotopyCategory]
    (hE : IsInfinityTopos.{u, u + 1} E) (hE' : IsInfinityTopos.{u, u + 1} E')
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {t : E _⦋0⦌} (_ht : IsFinal E t) {G F D : PointedVertex E t}
    {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
    (A : PointedDegreeZeroGroupAction δ₁ i₀) :
    PointedDegreeZeroGroupAction (δ₁.map Φ) (i₀.map Φ) := by
  let P := mapHomotopyCategory Φ
  have hEqΦ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
  let : P.IsEquivalence := hEqΦ.isEquivalence_mapHomotopyCategory
  letI : GrpObj (HomotopyCategory.mk G.obj) := A.grpObj
  let eP := P.asEquivalence
  -- Transport `GrpObj` along `eP.unitIso` and then pull back along `eP.fullyFaithfulInverse`.
  let eUnitG : HomotopyCategory.mk G.obj ≅ eP.inverse.obj (P.obj (HomotopyCategory.mk G.obj)) :=
    eP.unitIso.app (HomotopyCategory.mk G.obj)
  have hUnitGrp := existsUnique_grpObj_of_iso eUnitG
  let grpInv : GrpObj (eP.inverse.obj (P.obj (HomotopyCategory.mk G.obj))) := hUnitGrp.exists.choose
  have hUnitMon : letI := grpInv; IsMonHom eUnitG.hom := hUnitGrp.exists.choose_spec
  letI : GrpObj (eP.inverse.obj (P.obj (HomotopyCategory.mk G.obj))) := grpInv
  have hPGrp := existsUnique_grpObj_of_fullyFaithful eP.fullyFaithfulInverse
    (P.obj (HomotopyCategory.mk G.obj))
  let grpP : GrpObj (P.obj (HomotopyCategory.mk G.obj)) := hPGrp.exists.choose
  have hInv_mul : ∀ {Z : E'.HomotopyCategory}
      (f g : Z ⟶ P.obj (HomotopyCategory.mk G.obj)),
      letI := grpP
      eP.inverse.map (f * g) = eP.inverse.map f * eP.inverse.map g := hPGrp.exists.choose_spec
  have hP_mul : ∀ {Z : E.HomotopyCategory} (a b : Z ⟶ HomotopyCategory.mk G.obj),
      letI := grpP
      P.map (a * b) = P.map a * P.map b := fun {Z} a b ↦ by
    let : GrpObj (P.obj (HomotopyCategory.mk G.obj)) := grpP
    apply eP.fullyFaithfulInverse.map_injective
    rw [hInv_mul]
    apply (cancel_epi (eP.unitIso.app Z).hom).1
    have hNat : ∀ (m : Z ⟶ HomotopyCategory.mk G.obj),
        (eP.unitIso.app Z).hom ≫ eP.inverse.map (P.map m) = m ≫ eUnitG.hom := fun m ↦
      (eP.unitIso.hom.naturality m).symm
    change (eP.unitIso.app Z).hom ≫ eP.inverse.map (P.map (a * b)) =
      (eP.unitIso.app Z).hom ≫ (eP.inverse.map (P.map a) * eP.inverse.map (P.map b))
    rw [hNat (a * b), Hom.mul_def, Hom.mul_def, comp_lift_assoc, hNat a, hNat b,
      Category.assoc, hUnitMon.mul_hom, lift_map_assoc]
  letI := grpP
  -- Build `prodIsoP : P(prodObj) ≅ P(G) ⊗ P(F)` using the equivalence `P`.
  let G' : E'.HomotopyCategory := P.obj (HomotopyCategory.mk G.obj)
  let F' : E'.HomotopyCategory := P.obj (HomotopyCategory.mk F.obj)
  let eUnitF : HomotopyCategory.mk F.obj ≅ eP.inverse.obj F' :=
    eP.unitIso.app (HomotopyCategory.mk F.obj)
  let φProd : P.obj (HomotopyCategory.mk A.action.prodObj) ⟶ G' ⊗ F' :=
    lift (P.map (homMk A.action.prG)) (P.map (homMk A.action.prF))
  have hIsoProd : IsIso φProd := by
    let X' : E'.HomotopyCategory := G' ⊗ F'
    let ψ₀ : eP.inverse.obj X' ⟶ HomotopyCategory.mk A.action.prodObj :=
      lift (eP.inverse.map (fst G' F') ≫ eUnitG.inv)
        (eP.inverse.map (snd G' F') ≫ eUnitF.inv) ≫ A.prodIso.inv
    let ψ : X' ⟶ P.obj (HomotopyCategory.mk A.action.prodObj) :=
      (eP.counitIso.app X').inv ≫ P.map ψ₀
    have hψFst : ψ ≫ P.map (homMk A.action.prG) = fst G' F' := by
      dsimp only [ψ]
      rw [Category.assoc, ← P.map_comp, ← A.prodIso_fst]
      have h0 : ψ₀ ≫ A.prodIso.hom ≫ fst (HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj) =
          eP.inverse.map (fst G' F') ≫ eUnitG.inv := by
        dsimp only [ψ₀]; rw [Category.assoc, Iso.inv_hom_id_assoc, lift_fst]
      rw [h0, P.map_comp]
      have hNat : (eP.counitIso.app X').inv ≫ P.map (eP.inverse.map (fst G' F')) =
          fst G' F' ≫ (eP.counitIso.app G').inv := (eP.counitIso.inv.naturality (fst G' F')).symm
      rw [← Category.assoc, hNat, Category.assoc]
      have hTri' : (eP.counitIso.app G').inv ≫ P.map eUnitG.inv = 𝟙 G' := by
        have hEq : (eP.counitIso.app G').inv = P.map eUnitG.hom := by
          apply (cancel_mono (eP.counitIso.app G').hom).1
          rw [Iso.inv_hom_id]
          exact (eP.functor_unitIso_comp (HomotopyCategory.mk G.obj)).symm
        rw [hEq, ← P.map_comp, Iso.hom_inv_id, P.map_id]
      rw [hTri', Category.comp_id]
    have hψSnd : ψ ≫ P.map (homMk A.action.prF) = snd G' F' := by
      dsimp only [ψ]
      rw [Category.assoc, ← P.map_comp, ← A.prodIso_snd]
      have h0 : ψ₀ ≫ A.prodIso.hom ≫ snd (HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj) =
          eP.inverse.map (snd G' F') ≫ eUnitF.inv := by
        dsimp only [ψ₀]; rw [Category.assoc, Iso.inv_hom_id_assoc, lift_snd]
      rw [h0, P.map_comp]
      have hNat : (eP.counitIso.app X').inv ≫ P.map (eP.inverse.map (snd G' F')) =
          snd G' F' ≫ (eP.counitIso.app F').inv := (eP.counitIso.inv.naturality (snd G' F')).symm
      rw [← Category.assoc, hNat, Category.assoc]
      have hTri' : (eP.counitIso.app F').inv ≫ P.map eUnitF.inv = 𝟙 F' := by
        have hEq : (eP.counitIso.app F').inv = P.map eUnitF.hom := by
          apply (cancel_mono (eP.counitIso.app F').hom).1
          rw [Iso.inv_hom_id]
          exact (eP.functor_unitIso_comp (HomotopyCategory.mk F.obj)).symm
        rw [hEq, ← P.map_comp, Iso.hom_inv_id, P.map_id]
      rw [hTri', Category.comp_id]
    refine ⟨ψ, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := P.map_surjective (φProd ≫ ψ)
      rw [← hm]
      have h1 : m ≫ homMk A.action.prG = homMk A.action.prG := by
        apply P.map_injective
        rw [P.map_comp, hm, Category.assoc, hψFst]; exact lift_fst _ _
      have h2 : m ≫ homMk A.action.prF = homMk A.action.prF := by
        apply P.map_injective
        rw [P.map_comp, hm, Category.assoc, hψSnd]; exact lift_snd _ _
      have h3 : m ≫ A.prodIso.hom = A.prodIso.hom := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, A.prodIso_fst]; exact h1
        · rw [Category.assoc, A.prodIso_snd]; exact h2
      have hmId : m = 𝟙 _ := (cancel_mono A.prodIso.hom).1 (h3.trans (Category.id_comp _).symm)
      rw [hmId, P.map_id]
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [φProd]; rw [Category.assoc, lift_fst, hψFst, Category.id_comp]
      · dsimp only [φProd]; rw [Category.assoc, lift_snd, hψSnd, Category.id_comp]
  let prodIsoP := asIso φProd
  -- Verify `unit_eq` and `right_mul_law` in `ho(E')`.
  have hUnitP : homMk (G.point.map Φ) = toUnit _ ≫ η[G'] := by
    change P.map (homMk G.point) = 1
    have hOne : (homMk G.point : HomotopyCategory.mk t ⟶ HomotopyCategory.mk G.obj) = 1 := A.unit_eq
    have hIdem : P.map (homMk G.point) * P.map (homMk G.point) = P.map (homMk G.point) := by
      rw [← hP_mul, hOne, mul_one]
    exact mul_eq_left.1 hIdem
  have hPAct : ∀ {Z : E.HomotopyCategory} (g : Z ⟶ HomotopyCategory.mk G.obj)
      (x : Z ⟶ HomotopyCategory.mk F.obj),
      lift (P.map g) (P.map x) ≫ prodIsoP.inv ≫ P.map (homMk A.action.act) =
        P.map (lift g x ≫ A.actHom) := fun {Z} g x ↦ by
    have hL : lift (P.map g) (P.map x) ≫ prodIsoP.inv = P.map (lift g x ≫ A.prodIso.inv) := by
      apply (cancel_mono prodIsoP.hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [prodIsoP, asIso_hom, φProd]
        rw [Category.assoc, lift_fst, lift_fst, ← P.map_comp, ← A.prodIso_fst, Category.assoc,
          Iso.inv_hom_id_assoc, lift_fst]
      · dsimp only [prodIsoP, asIso_hom, φProd]
        rw [Category.assoc, lift_snd, lift_snd, ← P.map_comp, ← A.prodIso_snd, Category.assoc,
          Iso.inv_hom_id_assoc, lift_snd]
    rw [← Category.assoc, hL, ← P.map_comp, Category.assoc]
    rfl
  refine
    { action := A.action.map_of_isCategoricalEquivalence hE hE' hΦ
      grpObj := grpP
      unit_eq := hUnitP
      prodIso := prodIsoP
      prodIso_fst := lift_fst _ _
      prodIso_snd := lift_snd _ _
      right_mul_law := by
        let actP : G' ⊗ F' ⟶ F' := prodIsoP.inv ≫ P.map (homMk A.action.act)
        change (μ[G'] ▷ F') ≫ actP =
          lift (fst (G' ⊗ G') F' ≫ snd G' G')
            (lift (fst (G' ⊗ G') F' ≫ fst G' G') (snd (G' ⊗ G') F') ≫ actP) ≫ actP
        let W : E'.HomotopyCategory := (G' ⊗ G') ⊗ F'
        obtain ⟨W₀, ⟨eW⟩⟩ := Functor.EssSurj.mem_essImage (F := P) W
        apply (cancel_epi eW.hom).1
        obtain ⟨p₁, hp₁⟩ := P.map_surjective (eW.hom ≫ fst (G' ⊗ G') F' ≫ fst G' G')
        obtain ⟨p₂, hp₂⟩ := P.map_surjective (eW.hom ≫ fst (G' ⊗ G') F' ≫ snd G' G')
        obtain ⟨p₃, hp₃⟩ := P.map_surjective (eW.hom ≫ snd (G' ⊗ G') F')
        have hLHS : eW.hom ≫ (μ[G'] ▷ F') ≫ actP =
            lift (P.map (p₁ * p₂)) (P.map p₃) ≫ actP := by
          rw [← Category.assoc]
          refine congrArg (· ≫ actP) ?_
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, whiskerRight_fst, lift_fst, hP_mul, Hom.mul_def, hp₁, hp₂,
              ← Category.assoc eW.hom, ← Category.assoc eW.hom, ← Category.assoc eW.hom,
              ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
          · rw [Category.assoc, whiskerRight_snd, lift_snd, hp₃]
        have hRHS : eW.hom ≫ lift (fst (G' ⊗ G') F' ≫ snd G' G')
              (lift (fst (G' ⊗ G') F' ≫ fst G' G') (snd (G' ⊗ G') F') ≫ actP) ≫ actP =
            lift (P.map p₂) (lift (P.map p₁) (P.map p₃) ≫ actP) ≫ actP := by
          rw [← Category.assoc]
          refine congrArg (· ≫ actP) ?_
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, lift_fst, hp₂]
          · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc]
            refine congrArg (· ≫ actP) ?_
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, lift_fst, hp₁]
            · rw [Category.assoc, lift_snd, lift_snd, hp₃]
        rw [hLHS, hRHS, hPAct, hPAct, hPAct]
        congr 1
        have hA : (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ A.actHom =
            lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) ≫ A.actHom :=
          A.right_mul_law
        have hRight := congrArg (lift (lift p₁ p₂) p₃ ≫ ·) hA
        have hL' : lift (lift p₁ p₂) p₃ ≫
            (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) =
            lift (p₁ * p₂) p₃ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [Hom.mul_def]
        have hR' : lift (lift p₁ p₂) p₃ ≫
            lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ A.actHom) =
            lift p₂ (lift p₁ p₃ ≫ A.actHom) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd]
            rw [← Category.assoc]
            refine congrArg (· ≫ A.actHom) ?_
            apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hL', ← Category.assoc, hR'] at hRight
        exact hRight }

end GroupActionStructures

/-! ### Section 4: Comparing `pullShape K` with `v_f × u_K` in `pointSlice X y` and `GrpObj` on `f^* π₁(y)` -/

section PullShapeGroupObject

variable {X : SSet.{u + 1}} [X.Quasicategory] {x y : X _⦋0⦌}

/-- Restricting the overcategory of `f : Edge x y` to its source vertex `x`. -/
private def edgeSourceSlice (f : Edge x y) :
    simplicialOvercategory (SSet.yonedaEquiv.symm f.edge) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
    (by rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])

/-- Canonical equivalence `(pointSlice X y)_{/f} ⟶ pointSlice X x` via `nativeBaseIso f`. -/
private def iterSliceToSource (f : Edge x y) :
    simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  (nativeBaseIso f).hom ≫ edgeSourceSlice f

private theorem leftAnodyneExtensions_δ_one :
    leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
  let e : ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) ≅ (Δ[1] : SSet.{u + 1}) :=
    { hom := snd (Δ[0] : SSet.{u + 1}) Δ[1]
      inv := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 (Δ[1] : SSet.{u + 1}))
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      inv_hom_id := by simp }
  have h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      (SSet.ι₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) ≫ e.hom := by
    dsimp only [e]; rw [SSet.ι₀_snd, stdSimplex.δ_one_eq_const]
  rw [h]
  have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact leftFibrations.llp.comp_mem _ _
    (leftAnodyneExtensions_initialCylinderEndpoint (Δ[0] : SSet.{u + 1}))
    (leftFibrations.llp.of_isIso e.hom)

private theorem categoricalEquivalences_iterSliceToSource (f : Edge x y) :
    categoricalEquivalences (iterSliceToSource f) := by
  dsimp only [iterSliceToSource, edgeSourceSlice]
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  exact categoricalEquivalences_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2)) leftAnodyneExtensions_δ_one _)

/-- Product cone data for `v_f × w` in `Y := pointSlice X y`, with `SliceProducts` projections. -/
private structure SliceProdCone (f : Edge x y)
    (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) where
  cone : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  base_eq : simplicialJoinInr _ _ ≫ cone =
    coprod.desc (SSet.const (overcategoryVertex f)) (SSet.const w)
  isLimit :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsLimitDiagram cone
  ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ cone))
    (overcategoryVertex f)
  ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ cone)) w
  hev₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ cone
  hev₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ cone

private theorem exists_sliceProdCone (hX : IsInfinityTopos.{u, u + 1} X) (f : Edge x y)
    (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    Nonempty (SliceProdCone f w) := by
  let Y := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  have hY : IsInfinityTopos.{u, u + 1} Y := isInfinityTopos_simplicialOvercategory hX y
  have hFin : (twoPoints.{u + 1}).Finite := inferInstance
  obtain ⟨q, hq, hlim⟩ := hY.connectivityAmbient.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const (overcategoryVertex f)) (SSet.const w))
  have mkEv : ∀ (i : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) (z : Y _⦋0⦌)
      (hi : i ≫ coprod.desc (SSet.const (overcategoryVertex f)) (SSet.const w) = SSet.const z),
      ∃ e : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) z,
        SSet.yonedaEquiv.symm e.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ i) ≫ q := by
    intro i z hi
    let mapE : (Δ[1] : SSet.{u + 1}) ⟶ Y := (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ i) ≫ q
    have hSrc : Y.δ 1 (SSet.yonedaEquiv mapE) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [mapE]
      rw [← Category.assoc, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
      rw [h0, simplicialJoinInl_naturality, Category.id_comp]
    have hTgt : Y.δ 0 (SSet.yonedaEquiv mapE) = z := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [mapE]
      rw [← Category.assoc, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
      rw [h0, simplicialJoinInr_naturality, Category.assoc, hq, hi, SSet.yonedaEquiv_const]
    exact ⟨Edge.mk (SSet.yonedaEquiv mapE) hSrc hTgt, Equiv.symm_apply_apply _ _⟩
  obtain ⟨ev₁, hev₁⟩ := mkEv coprod.inl (overcategoryVertex f) (coprod.inl_desc _ _)
  obtain ⟨ev₂, hev₂⟩ := mkEv coprod.inr w (coprod.inr_desc _ _)
  exact ⟨⟨q, hq, hlim, ev₁, ev₂, hev₁, hev₂⟩⟩

/-- Map `overcategoryVertex ev₁` (in `Y_{/v_f}`) functorially on morphisms `m : w₁ ⟶ w₂` in `ho(Y)`. -/
private def sliceProdMap {f : Edge x y}
    {w₁ w₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (P₁ : SliceProdCone f w₁) (P₂ : SliceProdCone f w₂)
    (m : letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk w₁ ⟶ HomotopyCategory.mk w₂) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (overcategoryVertex P₁.ev₁) ⟶
      HomotopyCategory.mk (overcategoryVertex P₂.ev₁) :=
  letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (P₂.isLimit.exists_sliceSourceHom_comp_eq P₂.base_eq P₂.hev₁ P₂.hev₂ P₁.ev₁
    (homMk P₁.ev₂ ≫ m)).choose

private theorem sliceProdMap_spec {f : Edge x y}
    {w₁ w₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (P₁ : SliceProdCone f w₁) (P₂ : SliceProdCone f w₂)
    (m : letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk w₁ ⟶ HomotopyCategory.mk w₂) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    sliceSourceHom (sliceProdMap P₁ P₂ m) ≫ homMk P₂.ev₂ = homMk P₁.ev₂ ≫ m :=
  letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (P₂.isLimit.exists_sliceSourceHom_comp_eq P₂.base_eq P₂.hev₁ P₂.hev₂ P₁.ev₁
    (homMk P₁.ev₂ ≫ m)).choose_spec

private theorem sliceProdMap_comp {f : Edge x y}
    {w₁ w₂ w₃ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (P₁ : SliceProdCone f w₁) (P₂ : SliceProdCone f w₂) (P₃ : SliceProdCone f w₃)
    (m₁ : letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk w₁ ⟶ HomotopyCategory.mk w₂)
    (m₂ : letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk w₂ ⟶ HomotopyCategory.mk w₃) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    sliceProdMap P₁ P₂ m₁ ≫ sliceProdMap P₂ P₃ m₂ = sliceProdMap P₁ P₃ (m₁ ≫ m₂) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine P₃.isLimit.eq_of_sliceSourceHom_comp_eq P₃.base_eq P₃.hev₁ P₃.hev₂ ?_
  rw [sliceSourceHom_comp, Category.assoc, sliceProdMap_spec, ← Category.assoc, sliceProdMap_spec,
    Category.assoc, sliceProdMap_spec]

private theorem sliceProdMap_id {f : Edge x y}
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (P : SliceProdCone f w) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    sliceProdMap P P (𝟙 _) = 𝟙 _ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine P.isLimit.eq_of_sliceSourceHom_comp_eq P.base_eq P.hev₁ P.hev₂ ?_
  rw [sliceProdMap_spec, Category.comp_id, sliceSourceHom_id, Category.id_comp]

private theorem projection_map_eq_sliceSourceHom {C : SSet.{u}} [C.Quasicategory] {v : C _⦋0⦌}
    {a b : C _⦋0⦌} {f : Edge a v} {g : Edge b v}
    (k : letI : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk (overcategoryVertex g)) :
    letI : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C))).map k ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex g)) =
    eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex f)) ≫
      sliceSourceHom k := by
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hAux : ∀ {A B D : C.HomotopyCategory} (hAB : A = B) (u : A ⟶ D),
      eqToHom hAB ≫ eqToHom hAB.symm ≫ u = u := by
    rintro A _ D rfl u; simp
  dsimp only [sliceSourceHom]
  exact (hAux _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem projection_map_eq_sliceSourceHom_of_vertex {C : SSet.{u}} [C.Quasicategory]
    {v : C _⦋0⦌} {b : C _⦋0⦌} {g : Edge b v}
    (z : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (k : letI : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk z ⟶ HomotopyCategory.mk (overcategoryVertex g)) :
    letI : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let z₀ := overVertexEdgeStruct v z
    let eZ : HomotopyCategory.mk z ≅ HomotopyCategory.mk (overcategoryVertex z₀) :=
      eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct v z).symm)
    (mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C))).map k ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex g)) =
    (mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C))).map eZ.hom ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex z₀)) ≫
      sliceSourceHom (eZ.inv ≫ k) := by
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  intro z₀ eZ
  rw [← projection_map_eq_sliceSourceHom (eZ.inv ≫ k), ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_assoc]

set_option warn.classDefReducibility false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Given a `GrpObj` on `w` in `ho(pointSlice X y)`, `overcategoryVertex P.ev₁` inherits a
canonical `GrpObj` in `ho((pointSlice X y)_{/f})` via the Yoneda bijection
`Hom(a ⟶ f, f × w) ≃ Hom(a, w)` of `SliceProducts`. -/
private def sliceProdGrpObj (f : Edge x y)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk w)] (P : SliceProdCone f w) :
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    GrpObj (HomotopyCategory.mk (overcategoryVertex P.ev₁)) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let π := mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
  let F : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategoryᵒᵖ ⥤
      GrpCat.{u + 1} := π.op ⋙ yonedaGrpObj (HomotopyCategory.mk w)
  have hBi : ∀ (Z : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory),
      Function.Bijective (fun k : Z ⟶ HomotopyCategory.mk (overcategoryVertex P.ev₁) ↦
        π.map k ≫ eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex P.ev₁)) ≫ homMk P.ev₂) := fun Z ↦ by
    induction Z using HomotopyCategory.rec with
    | mk z =>
      let z₀ := overVertexEdgeStruct (overcategoryVertex f) z
      let eZ : HomotopyCategory.mk z ≅ HomotopyCategory.mk (overcategoryVertex z₀) :=
        eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct _ z).symm)
      have hKey : ∀ (k : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (overcategoryVertex P.ev₁)),
          π.map k ≫ eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex P.ev₁)) ≫ homMk P.ev₂ =
          π.map eZ.hom ≫ eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex z₀)) ≫
            sliceSourceHom (eZ.inv ≫ k) ≫ homMk P.ev₂ := fun k ↦ by
        have h := congrArg (· ≫ homMk P.ev₂) (projection_map_eq_sliceSourceHom_of_vertex z k)
        simpa only [Category.assoc] using h
      constructor
      · intro k₁ k₂ hEq
        dsimp only at hEq
        rw [hKey k₁, hKey k₂] at hEq
        have h1 : sliceSourceHom (eZ.inv ≫ k₁) ≫ homMk P.ev₂ =
            sliceSourceHom (eZ.inv ≫ k₂) ≫ homMk P.ev₂ :=
          (cancel_epi (eqToHom _)).1 ((cancel_epi (π.map eZ.hom)).1 hEq)
        have h2 : eZ.inv ≫ k₁ = eZ.inv ≫ k₂ :=
          P.isLimit.eq_of_sliceSourceHom_comp_eq P.base_eq P.hev₁ P.hev₂ h1
        exact (cancel_epi eZ.inv).1 h2
      · intro g
        obtain ⟨k₀, hk₀⟩ := P.isLimit.exists_sliceSourceHom_comp_eq P.base_eq P.hev₁ P.hev₂ z₀
          (eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex z₀)).symm ≫ π.map eZ.inv ≫ g)
        refine ⟨eZ.hom ≫ k₀, ?_⟩
        dsimp only
        have hAux' : ∀ {A B C : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory}
            (hAB : A = B) (u : A ⟶ C), eqToHom hAB ≫ eqToHom hAB.symm ≫ u = u := by
          rintro A _ C rfl u; simp
        rw [hKey (eZ.hom ≫ k₀), Iso.inv_hom_id_assoc, hk₀, hAux',
          ← Category.assoc, ← π.map_comp, Iso.hom_inv_id, π.map_id, Category.id_comp]
  let rep : (F ⋙ forget _).RepresentableBy (HomotopyCategory.mk (overcategoryVertex P.ev₁)) :=
    { homEquiv := fun {Z} ↦ Equiv.ofBijective _ (hBi Z)
      homEquiv_comp := fun {Z Z'} g k ↦ by
        change π.map (g ≫ k) ≫ _ = π.map g ≫ (π.map k ≫ _)
        rw [π.map_comp, Category.assoc] }
  exact GrpObj.ofRepresentableBy _ _ rep

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- On generalized elements `k₁, k₂ : Z ⟶ overcategoryVertex P.ev₁`, the multiplication of
`sliceProdGrpObj` satisfies `sliceSourceHom (k₁ * k₂) ≫ ev₂ = (sliceSourceHom k₁ ≫ ev₂) * (sliceSourceHom k₂ ≫ ev₂)`. -/
private theorem sliceProdGrpObj_mul_spec (f : Edge x y)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk w)] (P : SliceProdCone f w)
    {a : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {g : Edge a (overcategoryVertex f)}
    (k₁ k₂ : letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk (overcategoryVertex g) ⟶
          HomotopyCategory.mk (overcategoryVertex P.ev₁)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := sliceProdGrpObj f P
    sliceSourceHom (k₁ * k₂) ≫ homMk P.ev₂ =
      (sliceSourceHom k₁ ≫ homMk P.ev₂) * (sliceSourceHom k₂ ≫ homMk P.ev₂) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex P.ev₁)) := sliceProdGrpObj f P
  let π := mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
  have hMul := map_mul ((yonedaGrpObjIsoOfRepresentableBy
    (HomotopyCategory.mk (overcategoryVertex P.ev₁)) _ _).hom.app
    (op (HomotopyCategory.mk (overcategoryVertex g)))).hom k₁ k₂
  have hEval : ∀ (k : HomotopyCategory.mk (overcategoryVertex g) ⟶
      HomotopyCategory.mk (overcategoryVertex P.ev₁)),
      π.map k ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex P.ev₁)) ≫ homMk P.ev₂ =
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex g)) ≫
        sliceSourceHom k ≫ homMk P.ev₂ := fun k ↦ by
    have h := congrArg (· ≫ homMk P.ev₂) (projection_map_eq_sliceSourceHom k)
    simpa only [Category.assoc] using h
  have h1 : π.map (k₁ * k₂) ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex P.ev₁)) ≫ homMk P.ev₂ =
      (π.map k₁ ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex P.ev₁)) ≫ homMk P.ev₂) *
      (π.map k₂ ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex P.ev₁)) ≫ homMk P.ev₂) := hMul
  rw [hEval, hEval, hEval] at h1
  have h2 : eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex g)) ≫
      ((sliceSourceHom k₁ ≫ homMk P.ev₂) * (sliceSourceHom k₂ ≫ homMk P.ev₂)) =
      (eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex g)) ≫
        sliceSourceHom k₁ ≫ homMk P.ev₂) *
      (eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex g)) ≫
        sliceSourceHom k₂ ≫ homMk P.ev₂) := by
    simp only [Hom.mul_def, comp_lift_assoc]
  exact (cancel_epi (eqToHom _)).1 (h1.trans h2.symm)

/-- For a monoid homomorphism `m : w₁ ⟶ w₂` in `ho(pointSlice X y)`, `sliceProdMap P₁ P₂ m`
is a monoid homomorphism with respect to `sliceProdGrpObj`. -/
private theorem isMonHom_sliceProdMap (f : Edge x y)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    {w₁ w₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk w₁)] [GrpObj (HomotopyCategory.mk w₂)]
    (P₁ : SliceProdCone f w₁) (P₂ : SliceProdCone f w₂)
    (m : letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        HomotopyCategory.mk w₁ ⟶ HomotopyCategory.mk w₂)
    (hm : IsMonHom m) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := sliceProdGrpObj f P₁
    letI := sliceProdGrpObj f P₂
    IsMonHom (sliceProdMap P₁ P₂ m) := by
  let Y := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let Yv := simplicialOvercategory (SSet.const (overcategoryVertex f) : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let : Yv.Quasicategory := quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex P₁.ev₁)) := sliceProdGrpObj f P₁
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex P₂.ev₁)) := sliceProdGrpObj f P₂
  refine { one_hom := ?_, mul_hom := ?_ }
  · -- Check `η[P₁] ≫ sliceProdMap = η[P₂]` via `eq_of_sliceSourceHom_comp_eq` on `id_v_f`.
    have hId := (isFinal_overcategoryVertex_id (overcategoryVertex f))
    let tId := ((SimplicialMap.isHFinal_iff_isFinal _).2 hId).isTerminal_homotopyCategory.some
    let eUnit : HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex f))) ≅ 𝟙_ Yv.HomotopyCategory :=
      tId.uniqueUpToIso isTerminalTensorUnit
    apply (cancel_epi eUnit.hom).1
    rw [← Category.assoc]
    refine P₂.isLimit.eq_of_sliceSourceHom_comp_eq P₂.base_eq P₂.hev₁ P₂.hev₂ ?_
    have h1 : ∀ (w : Y _⦋0⦌) [GrpObj (HomotopyCategory.mk w)] (P : SliceProdCone f w),
        letI := sliceProdGrpObj f P
        sliceSourceHom (eUnit.hom ≫ η[HomotopyCategory.mk (overcategoryVertex P.ev₁)]) ≫ homMk P.ev₂ =
          toUnit _ ≫ η[HomotopyCategory.mk w] := by
      intro w _ P
      let : GrpObj (HomotopyCategory.mk (overcategoryVertex P.ev₁)) := sliceProdGrpObj f P
      let u := eUnit.hom ≫ η[HomotopyCategory.mk (overcategoryVertex P.ev₁)]
      have hu : u = 1 := by
        change eUnit.hom ≫ η[_] = toUnit _ ≫ η[_]
        exact congrArg (· ≫ η[_]) (toUnit_unique _ _)
      have hIdem : (sliceSourceHom u ≫ homMk P.ev₂) * (sliceSourceHom u ≫ homMk P.ev₂) =
          sliceSourceHom u ≫ homMk P.ev₂ := by
        rw [← sliceProdGrpObj_mul_spec f P u u, hu, mul_one]
      exact mul_eq_left.1 hIdem
    rw [sliceSourceHom_comp, Category.assoc, sliceProdMap_spec, ← Category.assoc, h1 w₁ P₁,
      h1 w₂ P₂, Category.assoc, hm.one_hom]
  · -- Check `μ[P₁] ≫ sliceProdMap = (sliceProdMap ⊗ₘ sliceProdMap) ≫ μ[P₂]`.
    let Q : Yv.HomotopyCategory :=
      HomotopyCategory.mk (overcategoryVertex P₁.ev₁) ⊗ HomotopyCategory.mk (overcategoryVertex P₁.ev₁)
    let q : Yv _⦋0⦌ := HomotopyCategory.objEquiv Q
    have hqEq : HomotopyCategory.mk q = Q := HomotopyCategory.objEquiv.symm_apply_apply Q
    let eQ : HomotopyCategory.mk (overcategoryVertex (overVertexEdgeStruct (overcategoryVertex f) q)) ≅ Q :=
      eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct _ q)) ≪≫ eqToIso hqEq
    apply (cancel_epi eQ.hom).1
    rw [← Category.assoc]
    refine P₂.isLimit.eq_of_sliceSourceHom_comp_eq P₂.base_eq P₂.hev₁ P₂.hev₂ ?_
    let k₁ := eQ.hom ≫ fst (HomotopyCategory.mk (overcategoryVertex P₁.ev₁)) _
    let k₂ := eQ.hom ≫ snd (HomotopyCategory.mk (overcategoryVertex P₁.ev₁)) _
    have hL : eQ.hom ≫ μ[HomotopyCategory.mk (overcategoryVertex P₁.ev₁)] = k₁ * k₂ := by
      simp only [Hom.mul_def, k₁, k₂, ← comp_lift_assoc, lift_fst_snd]
      rw [Category.id_comp]
    have hR : eQ.hom ≫ (sliceProdMap P₁ P₂ m ⊗ₘ sliceProdMap P₁ P₂ m) ≫
          μ[HomotopyCategory.mk (overcategoryVertex P₂.ev₁)] =
        (k₁ ≫ sliceProdMap P₁ P₂ m) * (k₂ ≫ sliceProdMap P₁ P₂ m) := by
      simp only [Hom.mul_def, k₁, k₂, ← Category.assoc]
      congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hL, hR, sliceSourceHom_comp, Category.assoc, sliceProdMap_spec, ← Category.assoc,
      sliceProdGrpObj_mul_spec, sliceProdGrpObj_mul_spec, sliceSourceHom_comp,
      sliceSourceHom_comp, Category.assoc, Category.assoc, sliceProdMap_spec]
    simp only [Hom.mul_def, Category.assoc, hm.mul_hom, lift_map_assoc]

/-! #### Natural isomorphism `lim(arrowShape (const k₀)) ≅ Ψ_f(v_f × y^K)` -/

/-- The `Δ[1]`-leg `Δ[1] ⟶ arrowShape (const k₀)` via `ptProdIso.inv`. -/
private abbrev pullPointInl {K : SSet.{u}} (k₀ : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ arrowShape (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ K) :=
  ptProdIso.inv ≫ arrowShapeInl (SSet.const k₀)

private theorem isPushout_pullPoint {K : SSet.{u}} (k₀ : K _⦋0⦌) :
    IsPushout (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ K)
      (pullPointInl k₀) (arrowShapeInr (SSet.const k₀)) := by
  have hTop : (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ ptProdIso.hom =
      stdSimplex.δ (0 : Fin 2) := by
    dsimp only [ptProdIso]; rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const]
  have hTop' : stdSimplex.δ (0 : Fin 2) ≫ ptProdIso.inv =
      (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
    rw [← hTop, Category.assoc, ptProdIso.hom_inv_id, Category.comp_id]
  have hCond : stdSimplex.δ (0 : Fin 2) ≫ pullPointInl k₀ =
      SSet.const k₀ ≫ arrowShapeInr (SSet.const k₀) := by
    rw [pullPointInl, ← Category.assoc, hTop']; exact pushout.condition
  refine ⟨⟨hCond⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ pushout.desc (ptProdIso.hom ≫ s.inl) s.inr (by rw [← Category.assoc, hTop, s.condition]))
    (fun s ↦ by rw [pullPointInl, Category.assoc, pushout.inl_desc, ptProdIso.inv_hom_id_assoc])
    (fun s ↦ pushout.inr_desc _ _ _)
    (fun s m hm1 hm2 ↦ pushout.hom_ext
      (by
        rw [pushout.inl_desc, ← hm1, pullPointInl, ← Category.assoc, ← Category.assoc,
          ptProdIso.hom_inv_id, Category.id_comp])
      (by rw [pushout.inr_desc]; exact hm2))⟩⟩

omit [X.Quasicategory] in
private theorem pullPointInl_comp_edgeDiagram (f : Edge x y) {K : SSet.{u + 1}} (k₀ : K _⦋0⦌) :
    pullPointInl k₀ ≫ edgeDiagram f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)) =
      SSet.yonedaEquiv.symm f.edge := by
  rw [pullPointInl, edgeDiagram, Category.assoc, ← Category.assoc (arrowShapeInl _),
    arrowShapeInl_proj, ← Category.assoc]
  have h : ptProdIso.inv ≫ snd (Δ[0] : SSet.{u + 1}) Δ[1] = 𝟙 (Δ[1] : SSet.{u + 1}) :=
    ptProdIso.inv_hom_id
  rw [h, Category.id_comp]

omit [X.Quasicategory] in
private theorem pullPointInr_comp_edgeDiagram (f : Edge x y) {K : SSet.{u + 1}} (k₀ : K _⦋0⦌) :
    arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K) ≫
      edgeDiagram f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)) =
      SSet.const y := by
  rw [edgeDiagram, arrowShapeInr_proj_assoc, const_one_comp_edge]

private theorem δ_one_comp_pullPointInl {K : SSet.{u}} (k₀ : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ pullPointInl k₀ =
      SSet.const ((arrowShapeZero (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ K)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ptProdIso.inv =
      (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [ptProdIso, stdSimplex.δ_one_eq_const]
  rw [pullPointInl, ← Category.assoc, h0]
  have hId : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
      𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  change arrowShapeZero (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ K) = _
  rw [← Category.id_comp (arrowShapeZero _), ← hId, SSet.const_comp, const_app_zero]

private theorem δ_zero_comp_pullPointInl {K : SSet.{u}} (k₀ : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ pullPointInl k₀ =
      SSet.const k₀ ≫ arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ K) :=
  (isPushout_pullPoint k₀).w

/-- The vertex in `(pointSlice X y)_{/f}` corresponding to an `EdgeLimitCone` over
`arrowShape (const k₀)`. -/
private def pullShapeSliceVert (f : Edge x y) {K : SSet.{u + 1}} (k₀ : K _⦋0⦌)
    (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))) :
    (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌ :=
  (nativeBaseIso f).inv.app (op ⦋0⦌)
    ((simplicialOvercategoryRestrict (pullPointInl k₀) (pullPointInl_comp_edgeDiagram f k₀)).app
      (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq))

omit [X.Quasicategory] in
private theorem iterSliceToSource_pullShapeSliceVert (f : Edge x y) {K : SSet.{u + 1}}
    (k₀ : K _⦋0⦌) (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))) :
    (iterSliceToSource f).app (op ⦋0⦌) (pullShapeSliceVert f k₀ c) =
      c.eval ((arrowShapeZero (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _) := by
  dsimp only [iterSliceToSource, pullShapeSliceVert]
  change (edgeSourceSlice f).app (op ⦋0⦌)
    (((nativeBaseIso f).inv ≫ (nativeBaseIso f).hom).app (op ⦋0⦌) _) = _
  rw [(nativeBaseIso f).inv_hom_id]
  change ((simplicialOvercategoryRestrict (pullPointInl k₀) (pullPointInl_comp_edgeDiagram f k₀) ≫
      edgeSourceSlice f).app (op ⦋0⦌)) (coneSliceVertex c.cone c.base_eq) = _
  dsimp only [edgeSourceSlice]
  rw [simplicialOvercategoryRestrict_comp_eq,
    simplicialOvercategoryRestrict_congr (δ_one_comp_pullPointInl k₀) _ _]
  rfl

omit [X.Quasicategory] in
private theorem projection_pullShapeSliceVert (f : Edge x y) {K : SSet.{u + 1}}
    (k₀ : K _⦋0⦌) (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))) :
    (simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).app
      (op ⦋0⦌) (pullShapeSliceVert f k₀ c) =
    (constantSliceRestrict y (SSet.const k₀)).app (op ⦋0⦌)
      ((simplicialOvercategoryRestrict (arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))
        (pullPointInr_comp_edgeDiagram f k₀)).app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)) := by
  dsimp only [pullShapeSliceVert]
  rw [← nativeBaseIso_projection f]
  change (edgeTargetSlice f).app (op ⦋0⦌)
    (((nativeBaseIso f).inv ≫ (nativeBaseIso f).hom).app (op ⦋0⦌) _) = _
  rw [(nativeBaseIso f).inv_hom_id]
  change ((simplicialOvercategoryRestrict (pullPointInl k₀) (pullPointInl_comp_edgeDiagram f k₀) ≫
      edgeTargetSlice f).app (op ⦋0⦌)) (coneSliceVertex c.cone c.base_eq) =
    ((simplicialOvercategoryRestrict (arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))
        (pullPointInr_comp_edgeDiagram f k₀) ≫
      constantSliceRestrict y (SSet.const k₀)).app (op ⦋0⦌)) (coneSliceVertex c.cone c.base_eq)
  dsimp only [edgeTargetSlice, constantSliceRestrict]
  rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq,
    simplicialOvercategoryRestrict_congr (δ_zero_comp_pullPointInl k₀) _ _]

private def homMapEq {A B : SSet.{u}} (F : A ⟶ B) {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌}
    (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (h₂ : F.app (op ⦋0⦌) a₂ = b₂)
    (m : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂) :
    HomotopyCategory.mk b₁ ⟶ HomotopyCategory.mk b₂ :=
  eqToHom (congrArg HomotopyCategory.mk h₁) ≫ (mapHomotopyCategory F).map m ≫
    eqToHom (congrArg HomotopyCategory.mk h₂)

private def isoMapEq {A B : SSet.{u}} (F : A ⟶ B) {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌}
    (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (h₂ : F.app (op ⦋0⦌) a₂ = b₂)
    (e : HomotopyCategory.mk a₁ ≅ HomotopyCategory.mk a₂) :
    HomotopyCategory.mk b₁ ≅ HomotopyCategory.mk b₂ :=
  eqToIso (congrArg HomotopyCategory.mk h₁) ≪≫ (mapHomotopyCategory F).mapIso e ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₂)

set_option backward.isDefEq.respectTransparency false in
private theorem homMapEq_id {A B : SSet.{u}} (F : A ⟶ B) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : b = F.app (op ⦋0⦌) a) :
    homMapEq F h h.symm (𝟙 (HomotopyCategory.mk a)) = 𝟙 (HomotopyCategory.mk b) := by
  subst h; dsimp only [homMapEq]; simp

set_option backward.isDefEq.respectTransparency false in
private theorem homMapEq_comp {A B C : SSet.{u}} (F : A ⟶ B) (G : B ⟶ C)
    {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌} {c₁ c₂ : C _⦋0⦌}
    (hb₁ : b₁ = F.app (op ⦋0⦌) a₁) (hb₂ : F.app (op ⦋0⦌) a₂ = b₂)
    (hc₁ : c₁ = G.app (op ⦋0⦌) b₁) (hc₂ : G.app (op ⦋0⦌) b₂ = c₂)
    (m : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂) :
    homMapEq G hc₁ hc₂ (homMapEq F hb₁ hb₂ m) =
      homMapEq (F ≫ G) (hc₁.trans (congrArg (G.app (op ⦋0⦌)) hb₁))
        ((congrArg (G.app (op ⦋0⦌)) hb₂).trans hc₂) m := by
  subst hb₁ hb₂ hc₁ hc₂
  dsimp only [homMapEq]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h := Functor.congr_hom (mapHomotopyCategory_comp_eq F G) m
  simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using h.symm

private theorem homMapEq_congr {A B : SSet.{u}} {F F' : A ⟶ B} (hF : F = F')
    {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌}
    (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (h₂ : F.app (op ⦋0⦌) a₂ = b₂)
    (h₁' : b₁ = F'.app (op ⦋0⦌) a₁) (h₂' : F'.app (op ⦋0⦌) a₂ = b₂)
    (m : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂) :
    homMapEq F h₁ h₂ m = homMapEq F' h₁' h₂' m := by
  subst hF; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homMapEq_comp_hom {A B : SSet.{u}} (F : A ⟶ B)
    {a₁ a₂ a₃ : A _⦋0⦌} {b₁ b₂ b₃ : B _⦋0⦌}
    (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (h₂ : F.app (op ⦋0⦌) a₂ = b₂) (h₃ : F.app (op ⦋0⦌) a₃ = b₃)
    (m₁ : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂)
    (m₂ : HomotopyCategory.mk a₂ ⟶ HomotopyCategory.mk a₃) :
    homMapEq F h₁ h₂ m₁ ≫ homMapEq F h₂.symm h₃ m₂ = homMapEq F h₁ h₃ (m₁ ≫ m₂) := by
  subst h₁ h₂ h₃
  dsimp only [homMapEq]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem homMapEq_homMk {A B : SSet.{u}} (F : A ⟶ B)
    {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌}
    (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (h₂ : F.app (op ⦋0⦌) a₂ = b₂)
    (e : Edge a₁ a₂) :
    homMapEq F h₁ h₂ (homMk e) = homMk ((e.map F).ofEq h₁.symm h₂) := by
  subst h₁ h₂
  dsimp only [homMapEq]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact SSet.mapHomotopyCategory_map_homMk F e

set_option backward.isDefEq.respectTransparency false in
private theorem homMapEq_rfl_right {A B : SSet.{u}} (F : A ⟶ B) {a₁ a₂ : A _⦋0⦌} {b₁ : B _⦋0⦌}
    (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (m : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂) :
    homMapEq F h₁ rfl m = eqToHom (congrArg HomotopyCategory.mk h₁) ≫ (mapHomotopyCategory F).map m := by
  subst h₁; dsimp only [homMapEq]; simp

private theorem homMapEq_eq_edgeConeResMap {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) {K' K : SSet.{u}} {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀)
    {hφDiag : φ ≫ edgeDiagram f π = edgeDiagram f π'}
    (h₁ : edgeConeEval f q hq v₀ hv₀ =
      (simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
        (const_edgeDiagram_eq f v' hv')).app (op ⦋0⦌)
        ((simplicialOvercategoryRestrict φ hφDiag).app (op ⦋0⦌) (coneSliceVertex q hq)))
    (m : HomotopyCategory.mk ((simplicialOvercategoryRestrict φ hφDiag).app (op ⦋0⦌)
        (coneSliceVertex q hq)) ⟶ HomotopyCategory.mk (coneSliceVertex q' hq')) :
    homMapEq (simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
        (const_edgeDiagram_eq f v' hv')) h₁ rfl m =
      edgeConeResMap f q hq q' hq' hlim' φ hφ v₀ hv₀ v' hv' hφv := by
  have hm : m = (isTerminal_coneSliceVertex hq' hlim').some.from _ :=
    (isTerminal_coneSliceVertex hq' hlim').some.hom_ext _ _
  rw [hm]
  exact homMapEq_rfl_right _ h₁ _

private theorem sliceSourceHom_eq_homMapEq {C : SSet.{u}} [C.Quasicategory] {v a b : C _⦋0⦌}
    {e₁ : Edge a v} {e₂ : Edge b v}
    (m : HomotopyCategory.mk (overcategoryVertex e₁) ⟶ HomotopyCategory.mk (overcategoryVertex e₂)) :
    sliceSourceHom m = homMapEq (simplicialOvercategoryProjection (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C))
      (simplicialOvercategoryProjection_overcategoryVertex e₁).symm
      (simplicialOvercategoryProjection_overcategoryVertex e₂) m := rfl

private theorem homMk_ofEq_eq {C : SSet.{u}} {a₁ a₂ b₁ b₂ : C _⦋0⦌}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Edge a₁ b₁) (q : Edge a₂ b₂) (hp : p.edge = q.edge) :
    homMk (p.ofEq ha hb) = homMk q := by
  subst ha hb; congr 1; exact Edge.ext hp

private theorem edge_map_edge {A B : SSet.{u}} (F : A ⟶ B) {a b : A _⦋0⦌} (e : Edge a b) :
    (e.map F).edge = F.app (op ⦋1⦌) e.edge := rfl

private theorem edge_ofEq_edge {A : SSet.{u}} {a a' b b' : A _⦋0⦌}
    (ha : a = a') (hb : b = b') (e : Edge a b) :
    (e.ofEq ha hb).edge = e.edge := rfl

/-- Canonical evaluation morphism `proj(pullShapeSliceVert f k₀ c) ⟶ cotensorEvaluation q hq k₀`
in `ho(pointSlice X y)` coming from finality of the limit cone `q`. -/
private def pullShapeEvalToCotensor (f : Edge x y) {K : SSet.{u + 1}} (k₀ : K _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hlim : IsLimitDiagram q)
    (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).app
        (op ⦋0⦌) (pullShapeSliceVert f k₀ c)) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq k₀) :=
  letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const y : K ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let tQ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_coneSliceVertex hlim hq)).isTerminal_homotopyCategory.some
  let r_K := (simplicialOvercategoryRestrict (arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))
    (pullPointInr_comp_edgeDiagram f k₀)).app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)
  homMapEq (constantSliceRestrict y (SSet.const k₀))
    (projection_pullShapeSliceVert f k₀ c) (restrict_eq_cotensorEvaluation hq k₀)
    (tQ.from (HomotopyCategory.mk r_K))

set_option maxHeartbeats 600000 in
/-- **Core comparison isomorphism in `ho((pointSlice X y)_{/f})`:**
`pullShapeSliceVert f k₀ c ≅ overcategoryVertex P.ev₁`, characterized by
`sliceSourceHom α ≫ ev₂ = pullShapeEvalToCotensor`. -/
private theorem exists_pullShapeToSliceProdIso (f : Edge x y) {K : SSet.{u + 1}} (k₀ : K _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hlim : IsLimitDiagram q)
    (P : SliceProdCone f (cotensorEvaluation q hq k₀))
    (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ e : HomotopyCategory.mk (overcategoryVertex
          (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀ c))) ≅
        HomotopyCategory.mk (overcategoryVertex P.ev₁),
      sliceSourceHom e.hom ≫ homMk P.ev₂ = pullShapeEvalToCotensor f k₀ hq hlim c := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : K ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.yonedaEquiv.symm f.edge)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f
      (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let u_Y := pullShapeSliceVert f k₀ c
  let u_Y₀ := overVertexEdgeStruct (overcategoryVertex f) u_Y
  let cV := coneSliceVertex c.cone c.base_eq
  let resInl := simplicialOvercategoryRestrict (pullPointInl k₀) (pullPointInl_comp_edgeDiagram f k₀)
  let resInr := simplicialOvercategoryRestrict (arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))
    (pullPointInr_comp_edgeDiagram f k₀)
  let evK : simplicialOvercategory (SSet.const y : K ⟶ X) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    constantSliceRestrict y (SSet.const k₀)
  let r_K := resInr.app (op ⦋0⦌) cV
  let qV := coneSliceVertex q hq
  -- Step 1: Forward map `α : overcategoryVertex u_Y₀ ⟶ overcategoryVertex P.ev₁` via `SliceProducts`.
  obtain ⟨α, hα⟩ := P.isLimit.exists_sliceSourceHom_comp_eq P.base_eq P.hev₁ P.hev₂ u_Y₀
    (pullShapeEvalToCotensor f k₀ hq hlim c)
  -- Step 2: Strict pullback of overcategories from `isPushout_pullPoint k₀`.
  have hPb := isPullback_simplicialOvercategoryRestrict_of_isPushout (isPushout_pullPoint k₀)
    (pullPointInl_comp_edgeDiagram f k₀) (pullPointInr_comp_edgeDiagram f k₀)
    (by rw [f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) (SSet.comp_const _ y)
  have hPbSq : IsPullback resInl resInr (edgeTargetSlice f) evK := hPb
  -- Step 3: Lift `P.ev₂` along the right fibration `evK` to `ev2Lift : a_K~ ⟶ qV`.
  have : Mono (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K) :=
    SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hRF : IsRightFibration evK := isRightFibration_simplicialOvercategoryRestrict _ _
  let ev2Raw : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ P.cone))
      (evK.app (op ⦋0⦌) qV) :=
    P.ev₂.ofEq rfl (restrict_eq_cotensorEvaluation hq k₀).symm
  obtain ⟨aLift, ev2Lift, hev2Lift⟩ := exists_edge_target_lift_of_isRightFibration hRF ev2Raw
  have haLift_evK : evK.app (op ⦋0⦌) aLift =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ P.cone) := by
    have h := congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)) hev2Lift
    rw [← Category.assoc, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact ev2Lift.src_eq ▸ h.trans ev2Raw.src_eq
  -- Step 4: Pair `(nativeBaseIso f (overcategoryVertex P.ev₁), aLift)` into `bV` in `X_{/(arrowShape)}`.
  let p_f := (nativeBaseIso f).hom.app (op ⦋0⦌) (overcategoryVertex P.ev₁)
  have hpf_tgt : (edgeTargetSlice f).app (op ⦋0⦌) p_f = evK.app (op ⦋0⦌) aLift := by
    dsimp only [p_f]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, nativeBaseIso_projection f,
      simplicialOvercategoryProjection_overcategoryVertex P.ev₁, haLift_evK]
  let bMap : (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (edgeDiagram f (arrowShapeProj (SSet.const k₀))) :=
    hPbSq.lift (SSet.yonedaEquiv.symm p_f) (SSet.yonedaEquiv.symm aLift) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hpf_tgt])
  let bV := SSet.yonedaEquiv bMap
  have hbInl : resInl.app (op ⦋0⦌) bV = p_f := by
    dsimp only [bV]
    rw [← SSet.yonedaEquiv_comp, hPbSq.lift_fst, Equiv.apply_symm_apply]
  have hbInr : resInr.app (op ⦋0⦌) bV = aLift := by
    dsimp only [bV]
    rw [← SSet.yonedaEquiv_comp, hPbSq.lift_snd, Equiv.apply_symm_apply]
  -- Step 5: Backward map `β : overcategoryVertex P.ev₁ ⟶ overcategoryVertex u_Y₀` from finality of `cV`.
  let tC := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_coneSliceVertex c.isLimit c.base_eq)).isTerminal_homotopyCategory.some
  let βRaw := tC.from (HomotopyCategory.mk bV)
  have hbY : (resInl ≫ (nativeBaseIso f).inv).app (op ⦋0⦌) bV = overcategoryVertex P.ev₁ := by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hbInl]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (nativeBaseIso f).hom_inv_id (op ⦋0⦌))
      (overcategoryVertex P.ev₁)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app, ConcreteCategory.id_apply] at h
    exact h
  have hcY : (resInl ≫ (nativeBaseIso f).inv).app (op ⦋0⦌) cV = overcategoryVertex u_Y₀ :=
    (overcategoryVertex_overVertexEdgeStruct (overcategoryVertex f) u_Y).symm
  let β : HomotopyCategory.mk (overcategoryVertex P.ev₁) ⟶
      HomotopyCategory.mk (overcategoryVertex u_Y₀) :=
    homMapEq (resInl ≫ (nativeBaseIso f).inv) hbY.symm hcY βRaw
  have hEv2Edge : (ev2Lift.map evK).edge = P.ev₂.edge := by
    dsimp only [Edge.map]
    have hE := congrArg SSet.yonedaEquiv hev2Lift
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hE
    exact hE
  -- Step 6: Prove `β ≫ α = 𝟙` using `P.isLimit.eq_of_sliceSourceHom_comp_eq` and finality of `qV`.
  have hβα : β ≫ α = 𝟙 _ := by
    refine P.isLimit.eq_of_sliceSourceHom_comp_eq P.base_eq P.hev₁ P.hev₂ ?_
    rw [sliceSourceHom_comp, Category.assoc, hα, sliceSourceHom_id, Category.id_comp,
      sliceSourceHom_eq_homMapEq]
    have hFunEq : (resInl ≫ (nativeBaseIso f).inv) ≫
        simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) =
        resInr ≫ evK := by
      rw [Category.assoc, ← nativeBaseIso_projection f, ← Category.assoc (nativeBaseIso f).inv,
        (nativeBaseIso f).inv_hom_id, Category.id_comp]
      exact hPbSq.w
    let tQ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hlim hq)).isTerminal_homotopyCategory.some
    have hCompQ : homMapEq resInr hbInr.symm rfl βRaw ≫ tQ.from (HomotopyCategory.mk r_K) =
        homMk ev2Lift := tQ.hom_ext _ _
    dsimp only [β, pullShapeEvalToCotensor]
    rw [homMapEq_comp,
      homMapEq_congr hFunEq _ _ (haLift_evK.symm.trans (congrArg (evK.app (op ⦋0⦌)) hbInr.symm))
        (projection_pullShapeSliceVert f k₀ c).symm,
      ← homMapEq_comp resInr evK hbInr.symm rfl haLift_evK.symm (projection_pullShapeSliceVert f k₀ c).symm,
      homMapEq_comp_hom evK haLift_evK.symm (projection_pullShapeSliceVert f k₀ c).symm
        (restrict_eq_cotensorEvaluation hq k₀),
      hCompQ, homMapEq_homMk]
    exact homMk_ofEq_eq _ _ _ _ hEv2Edge
  -- Step 7: Prove `α ≫ β = 𝟙` by lifting an edge representing `α` into `X_{/(arrowShape)}`.
  have hαβ : α ≫ β = 𝟙 _ := by
    obtain ⟨eα₀, heα₀⟩ := exists_edge_of_homotopyCategory_hom α
    let eα : Edge (overcategoryVertex u_Y₀) (overcategoryVertex P.ev₁) := eα₀
    have heα : homMk eα = α := heα₀
    let eαF : Edge (resInl.app (op ⦋0⦌) cV) p_f :=
      (eα.map (nativeBaseIso f).hom).ofEq
        (by
          have h1 : overcategoryVertex u_Y₀ = u_Y := overcategoryVertex_overVertexEdgeStruct _ u_Y
          rw [h1]; dsimp only [u_Y, pullShapeSliceVert]
          have h := ConcreteCategory.congr_hom
            (NatTrans.congr_app (nativeBaseIso f).inv_hom_id (op ⦋0⦌)) (resInl.app (op ⦋0⦌) cV)
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
            ConcreteCategory.id_apply] at h
          exact h)
        rfl
    have hSrcY : (edgeTargetSlice f).app (op ⦋0⦌) (resInl.app (op ⦋0⦌) cV) = evK.app (op ⦋0⦌) r_K := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hPbSq.w, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
    let eαY : Edge (evK.app (op ⦋0⦌) r_K) (evK.app (op ⦋0⦌) aLift) :=
      (eαF.map (edgeTargetSlice f)).ofEq hSrcY hpf_tgt
    let tQ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hlim hq)).isTerminal_homotopyCategory.some
    obtain ⟨ρEdge₀, hρEdge₀⟩ := exists_edge_of_homotopyCategory_hom (tQ.from (HomotopyCategory.mk r_K))
    let ρEdge : Edge r_K qV := ρEdge₀
    have hCompY : homMk eαY ≫ homMk (ev2Lift.map evK) = homMk (ρEdge.map evK) := by
      have hα_edge : eαY.edge =
          (eα.map (simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
            (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)))).edge := by
        rw [edge_ofEq_edge, edge_map_edge, edge_ofEq_edge, edge_map_edge, edge_map_edge,
          ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, nativeBaseIso_projection f]
      have hStep1 : homMk (eαY.ofEq (projection_pullShapeSliceVert f k₀ c).symm haLift_evK) =
          sliceSourceHom α := by
        rw [← heα, sliceSourceHom_eq_homMapEq, homMapEq_homMk]
        exact homMk_ofEq_eq _ _ _ _ hα_edge
      have hStep2 : homMk ((ev2Lift.map evK).ofEq haLift_evK (restrict_eq_cotensorEvaluation hq k₀)) =
          homMk P.ev₂ :=
        homMk_ofEq_eq _ _ _ _ hEv2Edge
      have hStep3 : homMk ((ρEdge.map evK).ofEq (projection_pullShapeSliceVert f k₀ c).symm
            (restrict_eq_cotensorEvaluation hq k₀)) =
          pullShapeEvalToCotensor f k₀ hq hlim c := by
        dsimp only [pullShapeEvalToCotensor]
        have hρ : tQ.from (HomotopyCategory.mk r_K) = homMk ρEdge := hρEdge₀.symm
        rw [hρ, homMapEq_homMk]
      have hOfEqComp : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ :
            (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
          (p : Edge A₁ B₁) (q : Edge B₁ C₁) (r : Edge A₁ C₁),
          homMk (p.ofEq hA hB) ≫ homMk (q.ofEq hB hC) = homMk (r.ofEq hA hC) →
          homMk p ≫ homMk q = homMk r := by
        rintro A₁ _ B₁ _ C₁ _ rfl rfl rfl p q r h; exact h
      exact hOfEqComp (projection_pullShapeSliceVert f k₀ c).symm haLift_evK
        (restrict_eq_cotensorEvaluation hq k₀) eαY (ev2Lift.map evK) (ρEdge.map evK)
        (by rw [hStep1, hStep2, hStep3]; exact hα)
    obtain ⟨compY⟩ := compStruct_of_homMk_comp_eq hCompY
    obtain ⟨eαLift, heαLift⟩ := exists_edge_lift_of_isRightFibration hRF ρEdge ev2Lift
      (SSet.yonedaEquiv.symm compY.simplex)
      (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, compY.d₁, edge_map_edge]
        exact (SSet.yonedaEquiv_symm_comp ρEdge.edge evK).symm)
      (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, compY.d₀, edge_map_edge]
        exact (SSet.yonedaEquiv_symm_comp ev2Lift.edge evK).symm)
    -- Pair `(eαF, eαLift)` into an actual edge `αRaw : Edge cV bV` in `X_{/(arrowShape)}`!
    have hPair : SSet.yonedaEquiv.symm eαF.edge ≫ edgeTargetSlice f =
        SSet.yonedaEquiv.symm eαLift.edge ≫ evK := by
      rw [heαLift, stdSimplex.δ_comp_yonedaEquiv_symm, compY.d₂,
        show eαY.edge = (edgeTargetSlice f).app (op ⦋1⦌) eαF.edge from rfl]
      exact SSet.yonedaEquiv_symm_comp eαF.edge (edgeTargetSlice f)
    let αMap : (Δ[1] : SSet.{u + 1}) ⟶
        simplicialOvercategory (edgeDiagram f (arrowShapeProj (SSet.const k₀))) :=
      hPbSq.lift (SSet.yonedaEquiv.symm eαF.edge) (SSet.yonedaEquiv.symm eαLift.edge) hPair
    have hαSrc : (simplicialOvercategory (edgeDiagram f (arrowShapeProj (SSet.const k₀)))).δ 1
        (SSet.yonedaEquiv αMap) = cV := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply hPbSq.hom_ext
      · rw [Category.assoc, hPbSq.lift_fst, eαF.δ_one_yonedaEquiv_symm]
        exact (SSet.yonedaEquiv_symm_comp cV resInl).symm
      · rw [Category.assoc, hPbSq.lift_snd, eαLift.δ_one_yonedaEquiv_symm]
        exact (SSet.yonedaEquiv_symm_comp cV resInr).symm
    have hαTgt : (simplicialOvercategory (edgeDiagram f (arrowShapeProj (SSet.const k₀)))).δ 0
        (SSet.yonedaEquiv αMap) = bV := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply hPbSq.hom_ext
      · rw [Category.assoc, hPbSq.lift_fst, eαF.δ_zero_yonedaEquiv_symm]
        dsimp only [bV]; rw [Equiv.symm_apply_apply, hPbSq.lift_fst]
      · rw [Category.assoc, hPbSq.lift_snd, eαLift.δ_zero_yonedaEquiv_symm]
        dsimp only [bV]; rw [Equiv.symm_apply_apply, hPbSq.lift_snd]
    let αRaw : Edge cV bV := ⟨SSet.yonedaEquiv αMap, hαSrc, hαTgt⟩
    have hEnd : homMk αRaw ≫ βRaw = 𝟙 (HomotopyCategory.mk cV) := tC.hom_ext _ _
    have hMapEnd := congrArg (homMapEq (resInl ≫ (nativeBaseIso f).inv) hcY.symm hcY) hEnd
    rw [homMapEq_id, ← homMapEq_comp_hom (resInl ≫ (nativeBaseIso f).inv) hcY.symm hbY hcY
      (homMk αRaw) βRaw, homMapEq_homMk] at hMapEnd
    have hαRawEq : homMk ((αRaw.map (resInl ≫ (nativeBaseIso f).inv)).ofEq hcY hbY) = α := by
      rw [← heα]; refine homMk_ofEq_eq _ _ _ _ ?_
      change (resInl ≫ (nativeBaseIso f).inv).app (op ⦋1⦌) (SSet.yonedaEquiv αMap) = eα.edge
      rw [← SSet.yonedaEquiv_comp, ← Category.assoc, hPbSq.lift_fst, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply, edge_ofEq_edge, edge_map_edge, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app, (nativeBaseIso f).hom_inv_id, NatTrans.id_app,
        ConcreteCategory.id_apply]
    rw [hαRawEq] at hMapEnd
    exact hMapEnd
  exact ⟨⟨α, β, hαβ, hβα⟩, hα⟩

/-- Transported comparison isomorphism in `ho(pointSlice X x)`:
`c.eval ≅ (iterSliceToSource f)(overcategoryVertex P.ev₁)`. -/
private def pullShapeIsoSliceProd (f : Edge x y) {K : SSet.{u + 1}} (k₀ : K _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hlim : IsLimitDiagram q)
    (P : SliceProdCone f (cotensorEvaluation q hq k₀))
    (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk
        (c.eval ((arrowShapeZero (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))
          (arrowShapeProj_zero_app _ _)) ≅
      HomotopyCategory.mk ((iterSliceToSource f).app (op ⦋0⦌) (overcategoryVertex P.ev₁)) :=
  letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let eY := (exists_pullShapeToSliceProdIso f k₀ hq hlim P c).choose
  have hΨ : (iterSliceToSource f).app (op ⦋0⦌)
        (overcategoryVertex (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀ c))) =
      c.eval ((arrowShapeZero (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _) := by
    rw [overcategoryVertex_overVertexEdgeStruct]
    exact iterSliceToSource_pullShapeSliceVert f k₀ c
  isoMapEq (iterSliceToSource f) hΨ.symm rfl eY

set_option maxHeartbeats 600000 in
/-- **Naturality of `pullShapeIsoSliceProd`** with respect to any pointed map `u : (K', k₀') ⟶ (K, k₀)`. -/
private theorem pullShapeIsoSliceProd_natural (f : Edge x y)
    {K K' : SSet.{u + 1}} {k₀ : K _⦋0⦌} {k₀' : K' _⦋0⦌}
    (u : K' ⟶ K) (hu : u.app (op ⦋0⦌) k₀' = k₀)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hlim : IsLimitDiagram q)
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) K' ⟶ X}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hlim' : IsLimitDiagram q')
    (P : SliceProdCone f (cotensorEvaluation q hq k₀))
    (P' : SliceProdCone f (cotensorEvaluation q' hq' k₀'))
    (c : EdgeLimitCone f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)))
    (c' : EdgeLimitCone f (arrowShapeProj (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K'))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let φ : arrowShape (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K') ⟶
        arrowShape (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K) :=
      arrowShapeMap (𝟙 (Δ[0] : SSet.{u + 1})) u
        (by rw [Category.id_comp, SSet.const_comp, hu])
    have hφv : φ.app (op ⦋0⦌) ((arrowShapeZero (SSet.const k₀')).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) =
        (arrowShapeZero (SSet.const k₀)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _
    c.res c' φ (arrowShapeMap_proj _ _ _)
        ((arrowShapeZero (SSet.const k₀)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _)
        ((arrowShapeZero (SSet.const k₀')).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _) hφv ≫
      (pullShapeIsoSliceProd f k₀' hq' hlim' P' c').hom =
    (pullShapeIsoSliceProd f k₀ hq hlim P c).hom ≫
      homMapEq (iterSliceToSource f) rfl rfl
        (sliceProdMap P P' (cotensorMap hq hq' hlim' u hu)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : K ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : K' ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f
      (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f
      (arrowShapeProj (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K')))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  intro φ hφv
  let eY := (exists_pullShapeToSliceProdIso f k₀ hq hlim P c).choose
  have heY : sliceSourceHom eY.hom ≫ homMk P.ev₂ = pullShapeEvalToCotensor f k₀ hq hlim c :=
    (exists_pullShapeToSliceProdIso f k₀ hq hlim P c).choose_spec
  let eY' := (exists_pullShapeToSliceProdIso f k₀' hq' hlim' P' c').choose
  have heY' : sliceSourceHom eY'.hom ≫ homMk P'.ev₂ = pullShapeEvalToCotensor f k₀' hq' hlim' c' :=
    (exists_pullShapeToSliceProdIso f k₀' hq' hlim' P' c').choose_spec
  -- First prove the commuting square in `ho(Yv)`!
  have hφDiag : φ ≫ edgeDiagram f (arrowShapeProj (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)) =
      edgeDiagram f (arrowShapeProj (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K')) := by
    dsimp only [edgeDiagram]; rw [arrowShapeMap_proj_assoc]
  let resφ := simplicialOvercategoryRestrict φ hφDiag
  let tC' := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_coneSliceVertex c'.isLimit c'.base_eq)).isTerminal_homotopyCategory.some
  let mRaw := tC'.from (HomotopyCategory.mk (resφ.app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)))
  let resInl := simplicialOvercategoryRestrict (pullPointInl k₀) (pullPointInl_comp_edgeDiagram f k₀)
  let resInl' := simplicialOvercategoryRestrict (pullPointInl k₀') (pullPointInl_comp_edgeDiagram f k₀')
  have hInlφ : pullPointInl k₀' ≫ φ = pullPointInl k₀ := by
    dsimp only [pullPointInl, φ, arrowShapeMap]
    rw [Category.assoc, pushout.inl_desc, id_whiskerRight, Category.id_comp]
  have hResInl : resφ ≫ resInl' = resInl := by
    dsimp only [resφ, resInl, resInl']
    rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_congr hInlφ _ _]
  have hSrcY : (resInl' ≫ (nativeBaseIso f).inv).app (op ⦋0⦌)
        (resφ.app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)) =
      overcategoryVertex (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀ c)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hResInl (op ⦋0⦌))
      (coneSliceVertex c.cone c.base_eq)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    rw [overcategoryVertex_overVertexEdgeStruct, NatTrans.comp_app, ConcreteCategory.comp_apply, h]
    rfl
  have hTgtY : (resInl' ≫ (nativeBaseIso f).inv).app (op ⦋0⦌) (coneSliceVertex c'.cone c'.base_eq) =
      overcategoryVertex (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀' c')) :=
    (overcategoryVertex_overVertexEdgeStruct _ _).symm
  let mY : HomotopyCategory.mk (overcategoryVertex
        (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀ c))) ⟶
      HomotopyCategory.mk (overcategoryVertex
        (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀' c'))) :=
    homMapEq (resInl' ≫ (nativeBaseIso f).inv) hSrcY.symm hTgtY mRaw
  have hSqY : mY ≫ eY'.hom = eY.hom ≫ sliceProdMap P P' (cotensorMap hq hq' hlim' u hu) := by
    refine P'.isLimit.eq_of_sliceSourceHom_comp_eq P'.base_eq P'.hev₁ P'.hev₂ ?_
    rw [sliceSourceHom_comp, Category.assoc, heY', sliceSourceHom_comp, Category.assoc,
      sliceProdMap_spec, ← Category.assoc, heY, sliceSourceHom_eq_homMapEq]
    let resInr := simplicialOvercategoryRestrict (arrowShapeInr (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K))
      (pullPointInr_comp_edgeDiagram f k₀)
    let resInr' := simplicialOvercategoryRestrict (arrowShapeInr (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K'))
      (pullPointInr_comp_edgeDiagram f k₀')
    have hInrφ : arrowShapeInr (SSet.const k₀') ≫ φ = u ≫ arrowShapeInr (SSet.const k₀) :=
      pushout.inr_desc _ _ _
    have hResInr : resφ ≫ resInr' = resInr ≫ constantSliceRestrict y u := by
      dsimp only [resφ, resInr, resInr', constantSliceRestrict]
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq,
        simplicialOvercategoryRestrict_congr hInrφ _ _]
    have hFunEq : (resInl' ≫ (nativeBaseIso f).inv) ≫
        simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) =
        resInr' ≫ constantSliceRestrict y (SSet.const k₀') := by
      rw [Category.assoc, ← nativeBaseIso_projection f, ← Category.assoc (nativeBaseIso f).inv,
        (nativeBaseIso f).inv_hom_id, Category.id_comp]
      dsimp only [resInl', resInr', edgeTargetSlice, constantSliceRestrict]
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq,
        simplicialOvercategoryRestrict_congr (δ_zero_comp_pullPointInl k₀') _ _]
    have hEvNat : constantSliceRestrict y u ≫
          constantSliceRestrict y (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K') =
        constantSliceRestrict y (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K) := by
      dsimp only [constantSliceRestrict]
      rw [simplicialOvercategoryRestrict_comp_eq,
        simplicialOvercategoryRestrict_congr (by rw [SSet.const_comp, hu]) _ _]
    let tQ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hlim hq)).isTerminal_homotopyCategory.some
    let tQ' := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hlim' hq')).isTerminal_homotopyCategory.some
    have hResInrPt : resInr'.app (op ⦋0⦌) (resφ.app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)) =
        (constantSliceRestrict y u).app (op ⦋0⦌)
          (resInr.app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hResInr (op ⦋0⦌))
        (coneSliceVertex c.cone c.base_eq)
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using h
    have hUniqQ' :
        homMapEq resInr' rfl rfl mRaw ≫
          tQ'.from (HomotopyCategory.mk (resInr'.app (op ⦋0⦌) (coneSliceVertex c'.cone c'.base_eq))) =
        homMapEq (constantSliceRestrict y u) hResInrPt rfl
          (tQ.from (HomotopyCategory.mk (resInr.app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq)))) ≫
        tQ'.from (HomotopyCategory.mk ((constantSliceRestrict y u).app (op ⦋0⦌) (coneSliceVertex q hq))) :=
      tQ'.hom_ext _ _
    have hCotEq : homMapEq (constantSliceRestrict y (SSet.const k₀'))
          (restrict_restrict_coneSliceVertex hq u hu).symm
          (restrict_eq_cotensorEvaluation hq' k₀')
          (tQ'.from (HomotopyCategory.mk ((constantSliceRestrict y u).app (op ⦋0⦌) (coneSliceVertex q hq)))) =
        cotensorMap hq hq' hlim' u hu := by
      obtain ⟨e₀, he⟩ := exists_edge_of_homotopyCategory_hom
        (tQ'.from (HomotopyCategory.mk ((constantSliceRestrict y u).app (op ⦋0⦌) (coneSliceVertex q hq))))
      let e : Edge ((constantSliceRestrict y u).app (op ⦋0⦌) (coneSliceVertex q hq))
          (coneSliceVertex q' hq') := e₀
      rw [← show homMk e = _ from he, homMapEq_homMk]
      dsimp only [cotensorMap]
      rw [finalClass_eq (isFinal_coneSliceVertex hlim' hq')
        (restrict_restrict_coneSliceVertex hq u hu) e]
      have hOfEqRight : ∀ {a₁ a₂ b₁ b₂ :
            (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (ha : a₁ = a₂) (hb : b₁ = b₂) (p : Edge a₁ b₁),
          homMk (p.ofEq ha hb) = homMk (p.ofEq ha rfl) ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
        rintro a₁ _ b₁ _ rfl rfl p; simp
      exact hOfEqRight _ _ _
    have hSrcEv : (simplicialOvercategoryProjection (SSet.const (overcategoryVertex f) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).app
        (op ⦋0⦌) (pullShapeSliceVert f k₀ c) =
      (constantSliceRestrict y (SSet.const k₀')).app (op ⦋0⦌)
        (resInr'.app (op ⦋0⦌) (resφ.app (op ⦋0⦌) (coneSliceVertex c.cone c.base_eq))) := by
      rw [hResInrPt, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hEvNat]
      exact projection_pullShapeSliceVert f k₀ c
    dsimp only [mY, pullShapeEvalToCotensor]
    rw [homMapEq_comp,
      homMapEq_congr hFunEq _ _ hSrcEv (projection_pullShapeSliceVert f k₀' c').symm,
      ← homMapEq_comp resInr' (constantSliceRestrict y (SSet.const k₀')) rfl rfl
        hSrcEv (projection_pullShapeSliceVert f k₀' c').symm,
      homMapEq_comp_hom (constantSliceRestrict y (SSet.const k₀')) hSrcEv
        (projection_pullShapeSliceVert f k₀' c').symm (restrict_eq_cotensorEvaluation hq' k₀'),
      hUniqQ',
      ← homMapEq_comp_hom (constantSliceRestrict y (SSet.const k₀')) hSrcEv
        (restrict_restrict_coneSliceVertex hq u hu) (restrict_eq_cotensorEvaluation hq' k₀'),
      homMapEq_comp (constantSliceRestrict y u) (constantSliceRestrict y (SSet.const k₀')),
      homMapEq_congr hEvNat _ _ (projection_pullShapeSliceVert f k₀ c)
        (restrict_eq_cotensorEvaluation hq k₀),
      hCotEq]
  -- Push the commuting square `hSqY` forward along `iterSliceToSource f` to `ho(pointSlice X x)`!
  have hΨ : (iterSliceToSource f).app (op ⦋0⦌)
        (overcategoryVertex (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀ c))) =
      c.eval ((arrowShapeZero (SSet.const k₀ : (Δ[0] : SSet.{u + 1}) ⟶ K)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _) := by
    rw [overcategoryVertex_overVertexEdgeStruct]; exact iterSliceToSource_pullShapeSliceVert f k₀ c
  have hΨ' : (iterSliceToSource f).app (op ⦋0⦌)
        (overcategoryVertex (overVertexEdgeStruct (overcategoryVertex f) (pullShapeSliceVert f k₀' c'))) =
      c'.eval ((arrowShapeZero (SSet.const k₀' : (Δ[0] : SSet.{u + 1}) ⟶ K')).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _) := by
    rw [overcategoryVertex_overVertexEdgeStruct]; exact iterSliceToSource_pullShapeSliceVert f k₀' c'
  have hCompΨ : (resInl' ≫ (nativeBaseIso f).inv) ≫ iterSliceToSource f =
      simplicialOvercategoryRestrict
        (SSet.const ((arrowShapeZero (SSet.const k₀')).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (const_edgeDiagram_eq f _ (arrowShapeProj_zero_app _ _)) := by
    dsimp only [iterSliceToSource, edgeSourceSlice, resInl']
    rw [Category.assoc, ← Category.assoc (nativeBaseIso f).inv, (nativeBaseIso f).inv_hom_id,
      Category.id_comp, simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_congr (δ_one_comp_pullPointInl k₀') _ _]
  have hResMatch : homMapEq (iterSliceToSource f) hΨ.symm hΨ' mY =
      c.res c' φ (arrowShapeMap_proj _ _ _)
        ((arrowShapeZero (SSet.const k₀)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _)
        ((arrowShapeZero (SSet.const k₀')).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (arrowShapeProj_zero_app _ _) hφv := by
    dsimp only [mY, EdgeLimitCone.res]
    exact (homMapEq_comp (resInl' ≫ (nativeBaseIso f).inv) (iterSliceToSource f)
      hSrcY.symm hTgtY hΨ.symm hΨ' mRaw).trans
      ((homMapEq_congr hCompΨ _ _
        (edgeConeEval_restrict f φ (arrowShapeMap_proj _ _ _) c.cone c.base_eq _
          (arrowShapeProj_zero_app _ _) _ (arrowShapeProj_zero_app _ _) hφv).symm rfl mRaw).trans
        (homMapEq_eq_edgeConeResMap f c.cone c.base_eq c'.cone c'.base_eq c'.isLimit
          φ (arrowShapeMap_proj _ _ _) _ (arrowShapeProj_zero_app _ _) _
          (arrowShapeProj_zero_app _ _) hφv _ mRaw))
  have hMapY := congrArg (homMapEq (iterSliceToSource f) hΨ.symm rfl) hSqY
  rw [← homMapEq_comp_hom (iterSliceToSource f) hΨ.symm hΨ' rfl mY eY'.hom,
    ← homMapEq_comp_hom (iterSliceToSource f) hΨ.symm rfl rfl eY.hom
      (sliceProdMap P P' (cotensorMap hq hq' hlim' u hu)),
    hResMatch] at hMapY
  have hIsoHom : ∀ {A B : SSet.{u + 1}} (F : A ⟶ B) {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌}
      (h₁ : b₁ = F.app (op ⦋0⦌) a₁) (h₂ : F.app (op ⦋0⦌) a₂ = b₂)
      (e : HomotopyCategory.mk a₁ ≅ HomotopyCategory.mk a₂),
      (isoMapEq F h₁ h₂ e).hom = homMapEq F h₁ h₂ e.hom := by
    rintro A B F a₁ a₂ b₁ b₂ rfl rfl e
    rfl
  dsimp only [pullShapeIsoSliceProd]
  rw [hIsoHom, hIsoHom, hMapY]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **Basepoint compatibility of `pullShapeIsoSliceProd`:** for `K = Sphere 0` and
`k₀ = boundaryLastVertex 1`, the canonical cone basepoint `c.basePointHom` maps under
`pullShapeIsoSliceProd` to the unit `η` of `sliceProdGrpObj f P` (transported along
`iterSliceToSource f`), up to the unique terminal isomorphism. -/
private theorem pullShapeIsoSliceProd_basePoint (hX : IsInfinityTopos.{u, u + 1} X) (f : Edge x y)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (Sphere.{u + 1} 0) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const y) (hlim : IsLimitDiagram q)
    (P : SliceProdCone f (cotensorEvaluation q hq (boundaryLastVertex 1)))
    (c : EdgeLimitCone f (arrowShapeProj (SSet.const (boundaryLastVertex 1))))
    [GrpObj (HomotopyCategory.mk
      (c.eval (pullBase 1) (pullBase_proj 1)))]
    (hGrp : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := sphereEvaluationGrpObj hq hlim
      letI := sliceProdGrpObj f P
      ∀ {z₁ : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
        (a b : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk (overcategoryVertex P.ev₁)),
        (homMapEq (iterSliceToSource f) rfl rfl (a * b) ≫
          (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv) =
        (homMapEq (iterSliceToSource f) rfl rfl a ≫
          (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv) *
        (homMapEq (iterSliceToSource f) rfl rfl b ≫
          (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv)) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    c.basePointHom (pullBase 1) (pullBase_proj 1) =
      toUnit _ ≫ η[HomotopyCategory.mk (c.eval (pullBase 1) (pullBase_proj 1))] := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))) :=
    sphereEvaluationGrpObj hq hlim
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex P.ev₁)) := sliceProdGrpObj f P
  -- Build the point cones `q₀` (over `Δ[0]`), `qA` (over `act2Base`), `P₀`, and `cId`!
  let pt0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hConstPt0 : (SSet.const pt0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨q₀, hq₀, hlim₀⟩ := hX.connectivityAmbient.exists_isLimitDiagram (Δ[0] : SSet.{u + 1})
    (SSet.const y)
  have hFinAct2 : (act2Base.{u + 1}).Finite := finite_act2Base
  obtain ⟨qA, hqA, hlimA⟩ := hX.connectivityAmbient.exists_isLimitDiagram act2Base.{u + 1}
    (SSet.const y)
  obtain ⟨P₀⟩ := exists_sliceProdCone hX f (cotensorEvaluation q₀ hq₀ pt0)
  have hFinId : (arrowShape (SSet.const pt0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0])).Finite := inferInstance
  obtain ⟨qId, hqId, hlimId⟩ := hX.connectivityAmbient.exists_isLimitDiagram
    (arrowShape (SSet.const pt0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]))
    (edgeDiagram f (arrowShapeProj (SSet.const pt0)))
  let cId : EdgeLimitCone f (arrowShapeProj (SSet.const pt0)) := ⟨qId, hqId, hlimId⟩
  -- Step 1: `m₀ := cotensorMap hq₀ hq hlim (from (Sphere 0)) : w₀ ⟶ w_{S¹}` is idempotent (`m₀ * m₀ = m₀`), hence `1`!
  let uS : Sphere.{u + 1} 0 ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from _
  let uA : act2Base.{u + 1} ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from _
  have huS : uS.app (op ⦋0⦌) (boundaryLastVertex 1) = pt0 :=
    stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  have huA : uA.app (op ⦋0⦌) act2BaseVertex = pt0 :=
    stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  have hCotComp : ∀ (s : Sphere.{u + 1} 0 ⟶ act2Base.{u + 1})
      (hs : s.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex),
      cotensorMap hq₀ hqA hlimA uA huA ≫ cotensorMap hqA hq hlim s hs =
        cotensorMap hq₀ hq hlim uS huS := fun s hs ↦ by
    obtain ⟨G, hG, hEq⟩ := exists_cotensorClass_eq hq₀ hlim₀
      (𝟙 (HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ pt0)))
    rw [← Category.id_comp (cotensorMap hq₀ hqA hlimA uA huA ≫ _),
      ← Category.id_comp (cotensorMap hq₀ hq hlim uS huS), ← hEq, ← Category.assoc,
      cotensorClass_comp_cotensorMap hq₀ hlim₀, cotensorClass_comp_cotensorMap hqA hlimA,
      cotensorClass_comp_cotensorMap hq₀ hlim₀]
    have hEqS : s ≫ uA = uS := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEqG : s ≫ uA ≫ G = uS ≫ G := by rw [← Category.assoc, hEqS]
    simp only [hEqG]
  have hm₀_one : cotensorMap hq₀ hq hlim uS huS = 1 := by
    have h1 : act2Sphere1.{u + 1}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      dsimp only [act2Sphere1, act2BaseVertex]
    have h2 : act2Sphere2.{u + 1}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      have hc := congrArg SSet.yonedaEquiv const_act2BaseVertex_eq_sphere2.{u + 1}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact hc.symm
    have h12 : act2Sphere12.{u + 1}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      have hc := congrArg SSet.yonedaEquiv const_act2BaseVertex_eq_sphere12.{u + 1}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact hc.symm
    have hMul := congrArg (cotensorMap hq₀ hqA hlimA uA huA ≫ ·)
      (cotensorMap_act2Sphere12_eq_mul hq hlim hqA hlimA)
    rw [hCotComp act2Sphere12 h12, comp_lift_assoc, hCotComp act2Sphere1 h1,
      hCotComp act2Sphere2 h2, ← Hom.mul_def] at hMul
    exact mul_eq_left.1 hMul.symm
  -- Step 2: `sliceProdMap P₀ P (cotensorMap uS) = 1` in `ho(Yv)`!
  have hSliceOne : sliceProdMap P₀ P (cotensorMap hq₀ hq hlim uS huS) = 1 := by
    have hIdem : sliceProdMap P₀ P (cotensorMap hq₀ hq hlim uS huS) *
        sliceProdMap P₀ P (cotensorMap hq₀ hq hlim uS huS) =
        sliceProdMap P₀ P (cotensorMap hq₀ hq hlim uS huS) := by
      refine P.isLimit.eq_of_sliceSourceHom_comp_eq P.base_eq P.hev₁ P.hev₂ ?_
      rw [sliceProdGrpObj_mul_spec f P, sliceProdMap_spec, hm₀_one]
      change (homMk P₀.ev₂ ≫ toUnit _ ≫ η[_]) * (homMk P₀.ev₂ ≫ toUnit _ ≫ η[_]) =
        homMk P₀.ev₂ ≫ toUnit _ ≫ η[_]
      have h1 : homMk P₀.ev₂ ≫ toUnit _ ≫ η[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))] = 1 := by
        change _ = toUnit _ ≫ η[_]; rw [← Category.assoc]; congr 1; exact toUnit_unique _ _
      rw [h1, mul_one]
    exact mul_eq_left.1 hIdem
  -- Step 3: Transport via `pullShapeIsoSliceProd_natural` for `uS : Sphere 0 ⟶ Δ[0]` and finality of `cId`!
  have hNat := pullShapeIsoSliceProd_natural f uS huS hq₀ hlim₀ hq hlim P₀ P cId c
  let vId : (arrowShape (SSet.const pt0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0])) _⦋0⦌ :=
    (arrowShapeZero (SSet.const pt0)).app (op ⦋0⦌) pt0
  have hFinCId : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (cId.eval vId (arrowShapeProj_zero_app _ _)) := by
    have hKey : ∀ (i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) (_ : i = 𝟙 (Δ[0] : SSet.{u + 1}))
        (c0 : EdgeLimitCone f (arrowShapeProj i)),
        IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (c0.eval ((arrowShapeZero i).app (op ⦋0⦌) pt0) (arrowShapeProj_zero_app _ _)) := by
      rintro _ rfl c0
      exact isFinal_edgeConeEval_of_leftAnodyneVertex f (𝟙 (Δ[0] : SSet.{u + 1}))
        (fun _ _ _ _ ↦ inferInstance) pt0 c0.cone c0.base_eq c0.isLimit
    exact hKey (SSet.const pt0) hConstPt0 cId
  let tIdX := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
  let tCId := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinCId).isTerminal_homotopyCategory.some
  let eFin : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
      HomotopyCategory.mk (cId.eval vId (arrowShapeProj_zero_app _ _)) :=
    tIdX.uniqueUpToIso tCId
  have hBP : c.basePointHom (pullBase 1) (pullBase_proj 1) =
      eFin.hom ≫ cId.res c (arrowShapeMap (𝟙 (Δ[0] : SSet.{u + 1})) uS
          (by rw [Category.id_comp, SSet.const_comp, huS])) (arrowShapeMap_proj _ _ _)
        vId (arrowShapeProj_zero_app _ _) (pullBase 1) (pullBase_proj 1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _) := by
    have h1 := edgeConeBasePoint_comp_resMap f cId.cone cId.base_eq cId.isLimit
      c.cone c.base_eq c.isLimit
      (arrowShapeMap (𝟙 (Δ[0] : SSet.{u + 1})) uS (by rw [Category.id_comp, SSet.const_comp, huS]))
      (arrowShapeMap_proj _ _ _) vId (arrowShapeProj_zero_app _ _)
      (pullBase 1) (pullBase_proj 1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _)
    dsimp only [EdgeLimitCone.basePointHom, EdgeLimitCone.res]
    rw [← h1]
    exact congrArg (· ≫ _) (tCId.hom_ext _ _)
  -- From `hNat`, `res(uS) = pullShapeIso₀.hom ≫ Ψ_f(1) ≫ pullShapeIso.inv`, hence idempotent = `1`!
  let mCId := cId.res c (arrowShapeMap (𝟙 (Δ[0] : SSet.{u + 1})) uS
      (by rw [Category.id_comp, SSet.const_comp, huS])) (arrowShapeMap_proj _ _ _)
    vId (arrowShapeProj_zero_app _ _) (pullBase 1) (pullBase_proj 1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _)
  have hmCId : mCId = (pullShapeIsoSliceProd f pt0 hq₀ hlim₀ P₀ cId).hom ≫
      homMapEq (iterSliceToSource f) rfl rfl
        (1 : HomotopyCategory.mk (overcategoryVertex P₀.ev₁) ⟶
          HomotopyCategory.mk (overcategoryVertex P.ev₁)) ≫
      (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv := by
    rw [← hSliceOne, ← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hPsiOne : (homMapEq (iterSliceToSource f) rfl rfl
        (1 : HomotopyCategory.mk (overcategoryVertex P₀.ev₁) ⟶
          HomotopyCategory.mk (overcategoryVertex P.ev₁)) ≫
      (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv) = 1 := by
    have hIdem :
        (homMapEq (iterSliceToSource f) rfl rfl
          (1 : HomotopyCategory.mk (overcategoryVertex P₀.ev₁) ⟶
            HomotopyCategory.mk (overcategoryVertex P.ev₁)) ≫
          (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv) *
        (homMapEq (iterSliceToSource f) rfl rfl
          (1 : HomotopyCategory.mk (overcategoryVertex P₀.ev₁) ⟶
            HomotopyCategory.mk (overcategoryVertex P.ev₁)) ≫
          (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv) =
        (homMapEq (iterSliceToSource f) rfl rfl
          (1 : HomotopyCategory.mk (overcategoryVertex P₀.ev₁) ⟶
            HomotopyCategory.mk (overcategoryVertex P.ev₁)) ≫
          (pullShapeIsoSliceProd f (boundaryLastVertex 1) hq hlim P c).inv) := by
      rw [← hGrp, mul_one]
    exact mul_eq_left.1 hIdem
  change c.basePointHom (pullBase 1) (pullBase_proj 1) = 1
  rw [hBP]
  change eFin.hom ≫ mCId = 1
  rw [hmCId, hPsiOne]
  change eFin.hom ≫ (pullShapeIsoSliceProd f pt0 hq₀ hlim₀ P₀ cId).hom ≫ toUnit _ ≫ η[_] =
    toUnit _ ≫ η[_]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ η[_]) (toUnit_unique _ _)

end PullShapeGroupObject

/-! ### Section 5: Group multiplication compatibility and main theorems (HTT Remark 6.5.1.5) -/

section MainGroupActionTheorems

variable {X : SSet.{u + 1}} [X.Quasicategory] {x y : X _⦋0⦌}

private theorem arrowShapeMap_base_id {A B B' : SSet.{u}} {i : A ⟶ B} {i' : A ⟶ B'}
    (v : B' ⟶ B) (hv : 𝟙 A ≫ i = i' ≫ v) (a : A _⦋0⦌) :
    (arrowShapeMap (𝟙 A) v hv).app (op ⦋0⦌)
      ((arrowShapeZero i').app (op ⦋0⦌) a) = (arrowShapeZero i).app (op ⦋0⦌) a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map (𝟙 A) v hv) (op ⦋0⦌)) a

private theorem arrowShapeMap_base_const {A B B' : SSet.{u}} {i : A ⟶ B}
    {i' : (Δ[0] : SSet.{u}) ⟶ B'} (a : A _⦋0⦌) (v : B' ⟶ B)
    (hv : SSet.const a ≫ i = i' ≫ v) :
    (arrowShapeMap (SSet.const a) v hv).app (op ⦋0⦌)
      ((arrowShapeZero i').app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      (arrowShapeZero i).app (op ⦋0⦌) a := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (arrowShapeZero_map (SSet.const a) v hv) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  exact h.trans (congrArg ((arrowShapeZero i).app (op ⦋0⦌)) (const_app_zero a _))

section

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The raw pullback multiplication and the truncation homomorphism determine
the point and the double-action formula for the specified group. -/
private theorem pullObj_unit_and_mulAct2_of_trunc (hX : IsInfinityTopos.{u, u + 1} X)
    {f : Edge x y} (S : RelativeHomotopySeq f)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (Sphere.{u + 1} 0) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = SSet.const y) (hlimS : IsLimitDiagram qS)
    (P_S : SliceProdCone f (cotensorEvaluation qS hqS (boundaryLastVertex 1)))
    [GrpObj (HomotopyCategory.mk (S.cones.pullVertex 1))]
    [GrpObj (HomotopyCategory.mk (S.pullObj 1).obj)]
    (hGrpComp :
      letI := sphereEvaluationGrpObj hqS hlimS
      letI := sliceProdGrpObj f P_S
      let eS := pullShapeIsoSliceProd f (boundaryLastVertex 1) hqS hlimS P_S (S.cones.pull 1)
      ∀ {z₁ : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
        (a b : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
        (homMapEq (iterSliceToSource f) rfl rfl (a * b) ≫ eS.inv) =
        (homMapEq (iterSliceToSource f) rfl rfl a ≫ eS.inv) *
        (homMapEq (iterSliceToSource f) rfl rfl b ≫ eS.inv))
    (hτGMon : IsMonHom (homMk (S.pullTrunc 1).truncEdge)) :
    homMk (S.pullObj 1).point = toUnit _ ≫ η[HomotopyCategory.mk (S.pullObj 1).obj] ∧
    ∀ (cPullAct2 : EdgeLimitCone f (arrowShapeProj (SSet.const act2BaseVertex))),
      cPullAct2.res (S.cones.pull 1) pullToPullAct2_12 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge =
        lift
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge)
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge) ≫
          μ[HomotopyCategory.mk (S.pullObj 1).obj] := by
  let : GrpObj (HomotopyCategory.mk (cotensorEvaluation qS hqS (boundaryLastVertex 1))) :=
    sphereEvaluationGrpObj hqS hlimS
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁)) := sliceProdGrpObj f P_S
  let eS := pullShapeIsoSliceProd f (boundaryLastVertex 1) hqS hlimS P_S (S.cones.pull 1)
  dsimp only at hGrpComp
  constructor
  · have hRawUnit := pullShapeIsoSliceProd_basePoint hX f hqS hlimS P_S (S.cones.pull 1) hGrpComp
    rw [← (S.pullTrunc 1).comm, EdgeLimitCone.homMk_basePointEdge, hRawUnit, Category.assoc,
      hτGMon.one_hom]
  · intro cPullAct2
    have hFinAct2 : (act2Base.{u + 1}).Finite := finite_act2Base
    obtain ⟨qA, hqA, hlimA⟩ := hX.connectivityAmbient.exists_isLimitDiagram act2Base.{u + 1}
      (SSet.const y)
    obtain ⟨P_A⟩ := exists_sliceProdCone hX f (cotensorEvaluation qA hqA act2BaseVertex)
    have h1 : act2Sphere1.{u + 1}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      dsimp only [act2Sphere1, act2BaseVertex]
    have h2 : act2Sphere2.{u + 1}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      have hc := congrArg SSet.yonedaEquiv const_act2BaseVertex_eq_sphere2.{u + 1}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact hc.symm
    have h12 : act2Sphere12.{u + 1}.app (op ⦋0⦌) (boundaryLastVertex 1) = act2BaseVertex := by
      have hc := congrArg SSet.yonedaEquiv const_act2BaseVertex_eq_sphere12.{u + 1}
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      exact hc.symm
    have hSliceMul : sliceProdMap P_A P_S (cotensorMap hqA hqS hlimS act2Sphere12 h12) =
        sliceProdMap P_A P_S (cotensorMap hqA hqS hlimS act2Sphere1 h1) *
        sliceProdMap P_A P_S (cotensorMap hqA hqS hlimS act2Sphere2 h2) := by
      refine P_S.isLimit.eq_of_sliceSourceHom_comp_eq P_S.base_eq P_S.hev₁ P_S.hev₂ ?_
      rw [sliceProdMap_spec, sliceProdGrpObj_mul_spec, sliceProdMap_spec, sliceProdMap_spec,
        cotensorMap_act2Sphere12_eq_mul hqS hlimS hqA hlimA]
      simp only [Hom.mul_def, comp_lift_assoc]
    let eA := pullShapeIsoSliceProd f act2BaseVertex hqA hlimA P_A cPullAct2
    have hNat1 := pullShapeIsoSliceProd_natural f act2Sphere1 h1 hqA hlimA hqS hlimS P_A P_S
      cPullAct2 (S.cones.pull 1)
    have hNat2 := pullShapeIsoSliceProd_natural f act2Sphere2 h2 hqA hlimA hqS hlimS P_A P_S
      cPullAct2 (S.cones.pull 1)
    have hNat12 := pullShapeIsoSliceProd_natural f act2Sphere12 h12 hqA hlimA hqS hlimS P_A P_S
      cPullAct2 (S.cones.pull 1)
    have hRawMul : cPullAct2.res (S.cones.pull 1) pullToPullAct2_12 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) =
        lift
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _))
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _)) ≫
          μ[HomotopyCategory.mk (S.cones.pullVertex 1)] := by
      have hR1 : cPullAct2.res (S.cones.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) =
          eA.hom ≫ homMapEq (iterSliceToSource f) rfl rfl
            (sliceProdMap P_A P_S (cotensorMap hqA hqS hlimS act2Sphere1 h1)) ≫ eS.inv := by
        rw [← Category.assoc, ← hNat1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only [EdgeLimitCone.res]
        exact edgeConeResMap_congr f _ _ _ _ _ rfl _ _ _ _ _ _ _ _
      have hR2 : cPullAct2.res (S.cones.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) =
          eA.hom ≫ homMapEq (iterSliceToSource f) rfl rfl
            (sliceProdMap P_A P_S (cotensorMap hqA hqS hlimS act2Sphere2 h2)) ≫ eS.inv := by
        rw [← Category.assoc, ← hNat2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only [EdgeLimitCone.res]
        exact edgeConeResMap_congr f _ _ _ _ _ rfl _ _ _ _ _ _ _ _
      have hR12 : cPullAct2.res (S.cones.pull 1) pullToPullAct2_12 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) =
          eA.hom ≫ homMapEq (iterSliceToSource f) rfl rfl
            (sliceProdMap P_A P_S (cotensorMap hqA hqS hlimS act2Sphere12 h12)) ≫ eS.inv := by
        rw [← Category.assoc, ← hNat12, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        dsimp only [EdgeLimitCone.res]
        exact edgeConeResMap_congr f _ _ _ _ _ rfl _ _ _ _ _ _ _ _
      rw [hR12, hR1, hR2, hSliceMul, hGrpComp, Hom.mul_def, comp_lift_assoc]
    rw [hRawMul, Category.assoc, hτGMon.mul_hom, lift_map_assoc]

end

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- **Theorem B (canonical `GrpObj` on `f^* π₁(y)` agrees with the double-action multiplication):**
For any ∞-topos `X`, morphism `f : Edge x y`, realization `S : RelativeHomotopySeq f`, and limit
cone `cPullAct2` on `pullAct2Shape`, `S.pullObj 1` admits a `GrpObj` structure (induced from the
canonical `π₁(y)` group object `sphereEvaluationGrpObj` via pullback along `f` and `0`-truncation)
such that:
1. its unit is `(S.pullObj 1).point`, and
2. `res(pullToPullAct2_12) ≫ τ_G = lift (res(pullToPullAct2_1) ≫ τ_G) (res(pullToPullAct2_2) ≫ τ_G) ≫ μ[G]`. -/
private theorem exists_grpObj_pullObj_one_eq_mulAct2 (hX : IsInfinityTopos.{u, u + 1} X)
    {f : Edge x y} (S : RelativeHomotopySeq f)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (cPullAct2 : EdgeLimitCone f (arrowShapeProj (SSet.const act2BaseVertex))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ G : GrpObj (HomotopyCategory.mk (S.pullObj 1).obj),
      letI := G
      homMk (S.pullObj 1).point = toUnit _ ≫ η[HomotopyCategory.mk (S.pullObj 1).obj] ∧
      cPullAct2.res (S.cones.pull 1) pullToPullAct2_12 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge =
        lift
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge)
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge) ≫
          μ[HomotopyCategory.mk (S.pullObj 1).obj] := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEx : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX x
  have hEy : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX y
  have hEyv : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
    isInfinityTopos_simplicialOvercategory hEy (overcategoryVertex f)
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    hEy.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
    hEyv.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  -- Choose the sphere cone and its slice product.
  obtain ⟨qS, hqS, hlimS⟩ := hX.connectivityAmbient.exists_isLimitDiagram (Sphere.{u + 1} 0)
    (SSet.const y)
  let : GrpObj (HomotopyCategory.mk (cotensorEvaluation qS hqS (boundaryLastVertex 1))) :=
    sphereEvaluationGrpObj hqS hlimS
  obtain ⟨P_S⟩ := exists_sliceProdCone hX f (cotensorEvaluation qS hqS (boundaryLastVertex 1))
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁)) := sliceProdGrpObj f P_S
  -- Transport `sliceProdGrpObj f P_S` along the equivalence `Ψ := iterSliceToSource f` and
  -- `eS := (pullShapeIsoSliceProd ...).symm` to `S.cones.pullVertex 1` in `ho(pointSlice X x)`.
  let Ψ := mapHomotopyCategory (iterSliceToSource f)
  have hEqΨ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    (iterSliceToSource f)).2 (categoricalEquivalences_iterSliceToSource f)
  let : Ψ.IsEquivalence := hEqΨ.isEquivalence_mapHomotopyCategory
  let eΨ := Ψ.asEquivalence
  let eUnitPS : HomotopyCategory.mk (overcategoryVertex P_S.ev₁) ≅
      eΨ.inverse.obj (Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁))) :=
    eΨ.unitIso.app (HomotopyCategory.mk (overcategoryVertex P_S.ev₁))
  have hUnitGrp := existsUnique_grpObj_of_iso eUnitPS
  let grpInv : GrpObj (eΨ.inverse.obj (Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁)))) :=
    hUnitGrp.exists.choose
  have hUnitMon : letI := grpInv; IsMonHom eUnitPS.hom := hUnitGrp.exists.choose_spec
  let : GrpObj (eΨ.inverse.obj (Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁)))) := grpInv
  have hΨGrp := existsUnique_grpObj_of_fullyFaithful eΨ.fullyFaithfulInverse
    (Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁)))
  let grpΨ : GrpObj (Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁))) := hΨGrp.exists.choose
  have hInvMul : ∀ {Z} (a b : Z ⟶ Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁))),
      letI := grpΨ
      eΨ.inverse.map (a * b) = eΨ.inverse.map a * eΨ.inverse.map b := hΨGrp.exists.choose_spec
  have hΨMul : ∀ {Z} (a b : Z ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
      letI := grpΨ
      Ψ.map (a * b) = Ψ.map a * Ψ.map b := fun {Z} a b ↦ by
    let : GrpObj (Ψ.obj (HomotopyCategory.mk (overcategoryVertex P_S.ev₁))) := grpΨ
    apply eΨ.fullyFaithfulInverse.map_injective
    rw [hInvMul]
    apply (cancel_epi (eΨ.unitIso.app Z).hom).1
    have hNat : ∀ (m : Z ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
        (eΨ.unitIso.app Z).hom ≫ eΨ.inverse.map (Ψ.map m) = m ≫ eUnitPS.hom := fun m ↦
      (eΨ.unitIso.hom.naturality m).symm
    change (eΨ.unitIso.app Z).hom ≫ eΨ.inverse.map (Ψ.map (a * b)) =
      (eΨ.unitIso.app Z).hom ≫ (eΨ.inverse.map (Ψ.map a) * eΨ.inverse.map (Ψ.map b))
    rw [hNat (a * b), Hom.mul_def, Hom.mul_def, comp_lift_assoc, hNat a, hNat b,
      Category.assoc, hUnitMon.mul_hom, lift_map_assoc]
  let : GrpObj (HomotopyCategory.mk ((iterSliceToSource f).app (op ⦋0⦌) (overcategoryVertex P_S.ev₁))) :=
    grpΨ
  let eS := pullShapeIsoSliceProd f (boundaryLastVertex 1) hqS hlimS P_S (S.cones.pull 1)
  have hRawGrp := existsUnique_grpObj_of_iso eS.symm
  let grpRaw : GrpObj (HomotopyCategory.mk (S.cones.pullVertex 1)) := hRawGrp.exists.choose
  have heSInvMon : letI := grpRaw; IsMonHom eS.inv := hRawGrp.exists.choose_spec
  let : GrpObj (HomotopyCategory.mk (S.cones.pullVertex 1)) := grpRaw
  have hGrpComp : ∀ {z₁ : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
      (a b : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
      (homMapEq (iterSliceToSource f) rfl rfl (a * b) ≫ eS.inv) =
      (homMapEq (iterSliceToSource f) rfl rfl a ≫ eS.inv) *
      (homMapEq (iterSliceToSource f) rfl rfl b ≫ eS.inv) := fun {z₁} a b ↦ by
    have hMap : ∀ (m : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk (overcategoryVertex P_S.ev₁)),
        homMapEq (iterSliceToSource f) rfl rfl m = Ψ.map m := fun m ↦ by
      dsimp only [homMapEq, Ψ]; simp
    rw [hMap (a * b), hMap a, hMap b, hΨMul a b, Hom.mul_def, Hom.mul_def, Category.assoc,
      heSInvMon.mul_hom, lift_map_assoc]
  obtain ⟨grpG, hτGMon, -⟩ := hEx.existsUnique_grpObj_zeroTruncation (S.pullTrunc 1).isLoc
  let _ : GrpObj (HomotopyCategory.mk (S.pullObj 1).obj) := grpG
  obtain ⟨hUnit, hMul⟩ := pullObj_unit_and_mulAct2_of_trunc hX S hqS hlimS P_S hGrpComp hτGMon
  exact ⟨grpG, hUnit, hMul cPullAct2⟩

private def pullAct2LimitCone (hX : IsInfinityTopos.{u, u + 1} X) (f : Edge x y) :
    EdgeLimitCone f (arrowShapeProj (SSet.const act2BaseVertex : (Δ[0] : SSet.{u + 1}) ⟶ act2Base)) := by
  let _ := finite_pullAct2Shape.{u + 1}
  let π := arrowShapeProj (SSet.const act2BaseVertex.{u + 1} :
    (Δ[0] : SSet.{u + 1}) ⟶ act2Base.{u + 1})
  exact Classical.choice (show Nonempty (EdgeLimitCone f π) from by
    obtain ⟨q, hq, hl⟩ := hX.connectivityAmbient.exists_isLimitDiagram _ (edgeDiagram f π)
    exact ⟨⟨q, hq, hl⟩⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Parameterized form of `exists_pointedDegreeZeroGroupAction_of_edge_infinityTopos` retaining
exact equality `A.grpObj = grpG` for any `grpG` satisfying `hUnitG` and `hMulAct2`. -/
private theorem exists_pointedDegreeZeroGroupAction_of_grpObj {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (grpG : GrpObj (HomotopyCategory.mk (S.pullObj 1).obj))
    (hUnitG : letI := grpG
      homMk (S.pullObj 1).point = toUnit _ ≫ η[HomotopyCategory.mk (S.pullObj 1).obj])
    (cPullAct2 : EdgeLimitCone f (arrowShapeProj (SSet.const act2BaseVertex)))
    (hMulAct2 :
      letI := grpG
      cPullAct2.res (S.cones.pull 1) pullToPullAct2_12 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge =
        lift
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge)
          (cPullAct2.res (S.cones.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
            pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
            (arrowShapeMap_base_id _ _ _) ≫ homMk (S.pullTrunc 1).truncEdge) ≫
          μ[HomotopyCategory.mk (S.pullObj 1).obj]) :
    ∃ A : PointedDegreeZeroGroupAction (S.δMap 0) (S.iMap 0), A.grpObj = grpG := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hE : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX x
  let B := S.cones
  let t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌ :=
    overcategoryVertex (Edge.id x)
  have ht : IsFinal _ t := isFinal_overcategoryVertex_id x
  let hTerm := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
  have ht0 : IsTruncatedObject 0 t := isTruncatedObject_zero_of_isFinal ht
  let G := S.pullObj 1
  let F := S.relObj 0
  let D := S.domObj 0
  have hG0 : IsTruncatedObject 0 G.obj := S.isTruncatedObject_pull 1
  have hF0 : IsTruncatedObject 0 F.obj := S.isTruncatedObject_rel 0
  have hD0 : IsTruncatedObject 0 D.obj := S.isTruncatedObject_dom 0
  -- Step 1: Build limit cones for the action shapes AND the double-action shapes.
  have mkCone : ∀ {K : SSet.{u + 1}} [K.Finite] (π : K ⟶ (Δ[1] : SSet.{u + 1})),
      Nonempty (EdgeLimitCone f π) := fun {K} _ π ↦ by
    obtain ⟨q, hq, hl⟩ := hX.connectivityAmbient.exists_isLimitDiagram K (edgeDiagram f π)
    exact ⟨⟨q, hq, hl⟩⟩
  let cLow : EdgeLimitCone f (arrowShapeProj (equatorLower.{u + 1} 0)) :=
    let _ := finite_hemiLowShape.{u + 1}; (mkCone _).some
  let cLowPt : EdgeLimitCone f (arrowShapeProj (lowerPoint.{u + 1} 0)) :=
    let _ := finite_lowPointShape.{u + 1}; (mkCone _).some
  let cAct : EdgeLimitCone f (arrowShapeProj (equatorUpper.{u + 1} 0 ≫ upperSphere.{u + 1} 0)) :=
    let _ := finite_degZeroActShape.{u + 1}; (mkCone _).some
  let cId : EdgeLimitCone f (arrowShapeProj (𝟙 (Δ[0] : SSet.{u + 1}))) :=
    let _ := finite_idArrowShape.{u + 1}; (mkCone _).some
  let cLowerId : EdgeLimitCone f (arrowShapeProj (𝟙 (Lower.{u + 1} 0))) :=
    let _ := finite_lower.{u + 1} 0; (mkCone _).some
  let cUpPt : EdgeLimitCone f (arrowShapeProj (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶ Upper.{u + 1} 0)) :=
    let _ := finite_upperPointShape.{u + 1}; (mkCone _).some
  let cBigon : EdgeLimitCone f (arrowShapeProj (SSet.const bigonVertex.{u + 1} :
      (Δ[0] : SSet.{u + 1}) ⟶ bigonShape.{u + 1})) :=
    let _ := finite_bigonPullShape.{u + 1}; (mkCone _).some
  let cAct2 : EdgeLimitCone f (arrowShapeProj (equatorUpper.{u + 1} 0 ≫ act2Inr.{u + 1})) :=
    let _ := finite_act2Shape.{u + 1}; (mkCone _).some
  -- Step 2: Use the specified group structure for the multiplication law.
  let : GrpObj (HomotopyCategory.mk G.obj) := grpG
  -- Step 3: Canonical isos `isoHemiLow`, `isoHemiTgt`, `isoBigon`, and finality of `cLowPt`, `cUpPt`.
  have hProjLow : hemiLowToFibArrow ≫
      arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator.{u + 1} 0)) =
      arrowShapeProj (equatorLower.{u + 1} 0) := arrowShapeMap_proj _ _ _
  let : IsIso ((B.fibArrow 0).res cLow hemiLowToFibArrow hProjLow
      (fibArrowBase 0) (fibArrowBase_proj 0) hemiLowBase hemiLowBase_proj
      hemiLowToFibArrow_base) :=
    ArrowConeBundle.isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_hemiLowToFibArrow f) _ _ _ _ _
  let isoFibToLow : HomotopyCategory.mk (B.fibArrowVertex 0) ≅
      HomotopyCategory.mk (cLow.eval hemiLowBase hemiLowBase_proj) :=
    asIso ((B.fibArrow 0).res cLow hemiLowToFibArrow hProjLow
      (fibArrowBase 0) (fibArrowBase_proj 0) hemiLowBase hemiLowBase_proj
      hemiLowToFibArrow_base)
  let isoHemiLow : HomotopyCategory.mk (B.fibJoinVertex 0) ≅
      HomotopyCategory.mk (cLow.eval hemiLowBase hemiLowBase_proj) :=
    B.fibJoinToArrowIso 0 ≪≫ isoFibToLow
  let isoHemiTgt : HomotopyCategory.mk (B.fibJoinVertex 0) ≅
      HomotopyCategory.mk (B.hemiTgtVertex 0) :=
    B.fibJoinToArrowIso 0 ≪≫ B.fibArrowToHemiTgtIso 0
  have hFinId : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (cId.eval idArrowBase idArrowBase_proj) :=
    isFinal_edgeConeEval_of_leftAnodyneVertex f (𝟙 (Δ[0] : SSet.{u + 1}))
      (fun _ _ _ _ ↦ inferInstance) (stdSimplex.obj₀Equiv.symm 0) cId.cone cId.base_eq cId.isLimit
  let : IsIso (cId.res cLowPt lowPointToId (arrowShapeMap_proj _ _ _)
      idArrowBase idArrowBase_proj lowPointBase lowPointBase_proj lowPointToId_base) :=
    ArrowConeBundle.isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_lowPointToId f) _ _ _ _ _
  have hFinLowPt : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (cLowPt.eval lowPointBase lowPointBase_proj) := by
    rw [← isTruncatedObject_neg_two_iff_isFinal,
      ← isTruncatedObject_iff_of_iso (asIso (cId.res cLowPt lowPointToId (arrowShapeMap_proj _ _ _)
        idArrowBase idArrowBase_proj lowPointBase lowPointBase_proj lowPointToId_base)),
      isTruncatedObject_neg_two_iff_isFinal]
    exact hFinId
  let : IsIso (cId.res cUpPt upperPointToId (arrowShapeMap_proj _ _ _)
      idArrowBase idArrowBase_proj upperPointBase upperPointBase_proj
      (arrowShapeMap_base_id _ _ _)) :=
    ArrowConeBundle.isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_upperPointToId f) _ _ _ _ _
  have hFinUpPt : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (cUpPt.eval upperPointBase upperPointBase_proj) := by
    rw [← isTruncatedObject_neg_two_iff_isFinal,
      ← isTruncatedObject_iff_of_iso (asIso (cId.res cUpPt upperPointToId (arrowShapeMap_proj _ _ _)
        idArrowBase idArrowBase_proj upperPointBase upperPointBase_proj
        (arrowShapeMap_base_id _ _ _))),
      isTruncatedObject_neg_two_iff_isFinal]
    exact hFinId
  let : IsIso (cBigon.res (B.pull 1) pullToBigonPull (arrowShapeMap_proj _ _ _)
      bigonPullBase bigonPullBase_proj (pullBase 1) (pullBase_proj 1)
      (arrowShapeMap_base_id _ _ _)) :=
    ArrowConeBundle.isIso_res_of_categoricalEquivalences _ _ _ _
      (categoricalEquivalences_restrict_pullToBigonPull f) _ _ _ _ _
  let isoBigonToPull : HomotopyCategory.mk (cBigon.eval bigonPullBase bigonPullBase_proj) ≅
      HomotopyCategory.mk (B.pullVertex 1) :=
    asIso (cBigon.res (B.pull 1) pullToBigonPull (arrowShapeMap_proj _ _ _)
      bigonPullBase bigonPullBase_proj (pullBase 1) (pullBase_proj 1)
      (arrowShapeMap_base_id _ _ _))
  -- Step 4: Build the raw pullback squares on `cAct` and `cAct2`!
  obtain ⟨sqPairRaw, eLeft', eTop', eBot', eRight', hPbPairRaw, hSidesPairRaw,
      heLeft', heTop', heBot', heRight'⟩ :=
    exists_isPullbackSquare_edgeConeEval_of_isPushout hX.connectivityAmbient.isCartesianFibration f
      isPushout_degZeroAct_pair
      (by unfold domToHemiLow; exact arrowShapeMap_proj _ _ _)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      (by unfold hemiTgtToAct; exact arrowShapeMap_proj _ _ _)
      (domBase 0) (domBase_proj 0)
      (B.dom 0) cLow (B.hemiTgt 0) cAct
  obtain ⟨sqProdRaw, pLeft', pTop', pBot', pRight', hPbProdRaw, hSidesProdRaw,
      hpLeft', hpTop', hpBot', hpRight'⟩ :=
    exists_isPullbackSquare_edgeConeEval_of_isPushout hX.connectivityAmbient.isCartesianFibration f
      isPushout_degZeroAct_prod
      (by unfold lowPointToHemiLow; exact arrowShapeMap_proj _ _ _)
      (by unfold lowPointToPull; exact arrowShapeMap_proj _ _ _)
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      (by unfold pullToAct; exact arrowShapeMap_proj _ _ _)
      lowPointBase lowPointBase_proj
      cLowPt cLow (B.pull 1) cAct
  obtain ⟨sqAct2Raw, qLeft', qTop', qBot', qRight', hPbAct2Raw, hSidesAct2Raw,
      hqLeft', hqTop', _, _⟩ :=
    exists_isPullbackSquare_edgeConeEval_of_isPushout hX.connectivityAmbient.isCartesianFibration f
      isPushout_act2
      (by unfold upperPointToAct; exact arrowShapeMap_proj _ _ _)
      (by unfold upperPointToBigonPull; exact arrowShapeMap_proj _ _ _)
      (by unfold actToAct2_1; exact arrowShapeMap_proj _ _ _)
      (by unfold bigonPullToAct2; exact arrowShapeMap_proj _ _ _)
      upperPointBase upperPointBase_proj
      cUpPt cAct cBigon cAct2
  have hOfEqRes : ∀ {K' K : SSet.{u + 1}} {π' : K' ⟶ (Δ[1] : SSet.{u + 1})}
      {π : K ⟶ (Δ[1] : SSet.{u + 1})}
      (Q : EdgeLimitCone f π) (Q' : EdgeLimitCone f π') (φ : K' ⟶ K) (hφ : φ ≫ π = π')
      {v₀ v₀' : K _⦋0⦌} (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
      (hv₀' : π.app (op ⦋0⦌) v₀' = stdSimplex.obj₀Equiv.symm 0) (hv0 : v₀ = v₀')
      {v₁ v₁' : K' _⦋0⦌} (hv₁ : π'.app (op ⦋0⦌) v₁ = stdSimplex.obj₀Equiv.symm 0)
      (hv₁' : π'.app (op ⦋0⦌) v₁' = stdSimplex.obj₀Equiv.symm 0) (hv1 : v₁ = v₁')
      (hφv : φ.app (op ⦋0⦌) v₁ = v₀) (hφv' : φ.app (op ⦋0⦌) v₁' = v₀')
      (e : Edge (edgeConeEval f Q.cone Q.base_eq v₀ hv₀)
        (edgeConeEval f Q'.cone Q'.base_eq v₁ hv₁))
      (he : homMk e = edgeConeResMap f Q.cone Q.base_eq Q'.cone Q'.base_eq Q'.isLimit
        φ hφ v₀ hv₀ v₁ hv₁ hφv)
      (ha : edgeConeEval f Q.cone Q.base_eq v₀ hv₀ = Q.eval v₀' hv₀')
      (hb : edgeConeEval f Q'.cone Q'.base_eq v₁ hv₁ = Q'.eval v₁' hv₁'),
      homMk (e.ofEq ha hb) = Q.res Q' φ hφ v₀' hv₀' v₁' hv₁' hφv' := by
    intro K' K π' π Q Q' φ hφ v₀ v₀' hv₀ hv₀' hv0 v₁ v₁' hv₁ hv₁' hv1 hφv hφv' e he ha hb
    subst hv0 hv1; exact he
  have hEqAct1 : ∀ h, edgeConeEval f cAct.cone cAct.base_eq
      (hemiLowToAct.app (op ⦋0⦌) (domToHemiLow.app (op ⦋0⦌) (domBase 0))) h =
      cAct.eval degZeroActBase degZeroActBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; rw [domToHemiLow_base, hemiLowToAct_base]
  have hEqAct2 : ∀ h, edgeConeEval f cAct.cone cAct.base_eq
      (hemiLowToAct.app (op ⦋0⦌) (lowPointToHemiLow.app (op ⦋0⦌) lowPointBase)) h =
      cAct.eval degZeroActBase degZeroActBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; rw [lowPointToHemiLow_base, hemiLowToAct_base]
  have hEqLow1 : ∀ h, edgeConeEval f cLow.cone cLow.base_eq
      (domToHemiLow.app (op ⦋0⦌) (domBase 0)) h = cLow.eval hemiLowBase hemiLowBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; exact domToHemiLow_base
  have hEqLow2 : ∀ h, edgeConeEval f cLow.cone cLow.base_eq
      (lowPointToHemiLow.app (op ⦋0⦌) lowPointBase) h = cLow.eval hemiLowBase hemiLowBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; exact lowPointToHemiLow_base
  have hEqTgt : ∀ h, edgeConeEval f (B.hemiTgt 0).cone (B.hemiTgt 0).base_eq
      ((domToHemiTgt 0).app (op ⦋0⦌) (domBase 0)) h = B.hemiTgtVertex 0 := fun _ ↦ by
    dsimp only [ArrowConeBundle.hemiTgtVertex, EdgeLimitCone.eval]; congr 1; exact domToHemiTgt_base 0
  have hEqPull : ∀ h, edgeConeEval f (B.pull 1).cone (B.pull 1).base_eq
      (lowPointToPull.app (op ⦋0⦌) lowPointBase) h = B.pullVertex 1 := fun _ ↦ by
    dsimp only [ArrowConeBundle.pullVertex, EdgeLimitCone.eval]; congr 1; exact lowPointToPull_base
  have hUpActBase : upperPointToAct.{u + 1}.app (op ⦋0⦌) upperPointBase = degZeroActBase :=
    arrowShapeMap_base_const _ _ _
  have hUpBigonBase : upperPointToBigonPull.{u + 1}.app (op ⦋0⦌) upperPointBase = bigonPullBase :=
    arrowShapeMap_base_id _ _ _
  have hAct1Base : actToAct2_1.{u + 1}.app (op ⦋0⦌) degZeroActBase = act2ShapeBase :=
    arrowShapeMap_base_id _ _ _
  have hAct2Base : actToAct2_2.{u + 1}.app (op ⦋0⦌) degZeroActBase = act2ShapeBase :=
    arrowShapeMap_base_id _ _ _
  have hAct12Base : actToAct2_12.{u + 1}.app (op ⦋0⦌) degZeroActBase = act2ShapeBase :=
    arrowShapeMap_base_id _ _ _
  have hBigonAct2Base : bigonPullToAct2.{u + 1}.app (op ⦋0⦌) bigonPullBase = act2ShapeBase :=
    arrowShapeMap_base_const _ _ _
  have hPullAct2Act2Base : pullAct2ToAct2.{u + 1}.app (op ⦋0⦌) pullAct2Base = act2ShapeBase :=
    arrowShapeMap_base_const _ _ _
  have hEqAct2_apex : ∀ h, edgeConeEval f cAct2.cone cAct2.base_eq
      (actToAct2_1.app (op ⦋0⦌) (upperPointToAct.app (op ⦋0⦌) upperPointBase)) h =
      cAct2.eval act2ShapeBase act2ShapeBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1; rw [hUpActBase, hAct1Base]
  have hEqAct2_act : ∀ h, edgeConeEval f cAct.cone cAct.base_eq
      (upperPointToAct.app (op ⦋0⦌) upperPointBase) h =
      cAct.eval degZeroActBase degZeroActBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1
  have hEqAct2_bigon : ∀ h, edgeConeEval f cBigon.cone cBigon.base_eq
      (upperPointToBigonPull.app (op ⦋0⦌) upperPointBase) h =
      cBigon.eval bigonPullBase bigonPullBase_proj := fun _ ↦ by
    dsimp only [EdgeLimitCone.eval]; congr 1
  let eLeft := eLeft'.ofEq (hEqAct1 _) (hEqTgt _)
  let eTop := eTop'.ofEq (hEqAct1 _) (hEqLow1 _)
  let eBot := eBot'.ofEq (hEqTgt _) rfl
  let eRight := eRight'.ofEq (hEqLow1 _) rfl
  have hSidesPair : IsSquareWithSides sqPairRaw eLeft eTop eBot eRight :=
    hSidesPairRaw.of_edge_eq rfl rfl rfl rfl
  let pLeft := pLeft'.ofEq (hEqAct2 _) (hEqPull _)
  let pTop := pTop'.ofEq (hEqAct2 _) (hEqLow2 _)
  let pBot := pBot'.ofEq (hEqPull _) rfl
  let pRight := pRight'.ofEq (hEqLow2 _) rfl
  have hSidesProd : IsSquareWithSides sqProdRaw pLeft pTop pBot pRight :=
    hSidesProdRaw.of_edge_eq rfl rfl rfl rfl
  let qLeft := qLeft'.ofEq (hEqAct2_apex _) (hEqAct2_bigon _)
  let qTop := qTop'.ofEq (hEqAct2_apex _) (hEqAct2_act _)
  let qBot := qBot'.ofEq (hEqAct2_bigon _) rfl
  let qRight := qRight'.ofEq (hEqAct2_act _) rfl
  have hSidesAct2 : IsSquareWithSides sqAct2Raw qLeft qTop qBot qRight :=
    hSidesAct2Raw.of_edge_eq rfl rfl rfl rfl
  have heLeft : homMk eLeft = cAct.res (B.hemiTgt 0) hemiTgtToAct
      (by unfold hemiTgtToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj (hemiTgtBase 0) (hemiTgtBase_proj 0) hemiTgtToAct_base :=
    hOfEqRes cAct (B.hemiTgt 0) hemiTgtToAct _ _ _ (by rw [domToHemiLow_base, hemiLowToAct_base])
      _ _ (domToHemiTgt_base 0) _ hemiTgtToAct_base eLeft' heLeft' (hEqAct1 _) (hEqTgt _)
  have heTop : homMk eTop = cAct.res cLow hemiLowToAct
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj hemiLowBase hemiLowBase_proj hemiLowToAct_base :=
    hOfEqRes cAct cLow hemiLowToAct _ _ _ (by rw [domToHemiLow_base, hemiLowToAct_base])
      _ _ domToHemiLow_base _ hemiLowToAct_base eTop' heTop' (hEqAct1 _) (hEqLow1 _)
  have heBot : homMk eBot = (B.hemiTgt 0).res (B.dom 0) (domToHemiTgt 0)
      (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
      (hemiTgtBase 0) (hemiTgtBase_proj 0) (domBase 0) (domBase_proj 0) (domToHemiTgt_base 0) :=
    hOfEqRes (B.hemiTgt 0) (B.dom 0) (domToHemiTgt 0) _ _ _ (domToHemiTgt_base 0)
      _ _ rfl _ (domToHemiTgt_base 0) eBot' heBot' (hEqTgt _) rfl
  have heRight : homMk eRight = cLow.res (B.dom 0) domToHemiLow
      (by unfold domToHemiLow; exact arrowShapeMap_proj _ _ _)
      hemiLowBase hemiLowBase_proj (domBase 0) (domBase_proj 0) domToHemiLow_base :=
    hOfEqRes cLow (B.dom 0) domToHemiLow _ _ _ domToHemiLow_base
      _ _ rfl _ domToHemiLow_base eRight' heRight' (hEqLow1 _) rfl
  have hpLeft : homMk pLeft = cAct.res (B.pull 1) pullToAct
      (by unfold pullToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj (pullBase 1) (pullBase_proj 1) pullToAct_base :=
    hOfEqRes cAct (B.pull 1) pullToAct _ _ _ (by rw [lowPointToHemiLow_base, hemiLowToAct_base])
      _ _ lowPointToPull_base _ pullToAct_base pLeft' hpLeft' (hEqAct2 _) (hEqPull _)
  have hpTop : homMk pTop = cAct.res cLow hemiLowToAct
      (by unfold hemiLowToAct; exact arrowShapeMap_proj _ _ _)
      degZeroActBase degZeroActBase_proj hemiLowBase hemiLowBase_proj hemiLowToAct_base :=
    hOfEqRes cAct cLow hemiLowToAct _ _ _ (by rw [lowPointToHemiLow_base, hemiLowToAct_base])
      _ _ lowPointToHemiLow_base _ hemiLowToAct_base pTop' hpTop' (hEqAct2 _) (hEqLow2 _)
  have hpTopEq : homMk pTop = homMk eTop := hpTop.trans heTop.symm
  have hqLeft : homMk qLeft = cAct2.res cBigon bigonPullToAct2
      (by unfold bigonPullToAct2; exact arrowShapeMap_proj _ _ _)
      act2ShapeBase act2ShapeBase_proj bigonPullBase bigonPullBase_proj hBigonAct2Base :=
    hOfEqRes cAct2 cBigon bigonPullToAct2 _ _ _ (by rw [hUpActBase, hAct1Base])
      _ _ hUpBigonBase _ hBigonAct2Base qLeft' hqLeft' (hEqAct2_apex _) (hEqAct2_bigon _)
  have hqTop : homMk qTop = cAct2.res cAct actToAct2_1
      (by unfold actToAct2_1; exact arrowShapeMap_proj _ _ _)
      act2ShapeBase act2ShapeBase_proj degZeroActBase degZeroActBase_proj hAct1Base :=
    hOfEqRes cAct2 cAct actToAct2_1 _ _ _ (by rw [hUpActBase, hAct1Base])
      _ _ hUpActBase _ hAct1Base qTop' hqTop' (hEqAct2_apex _) (hEqAct2_act _)
  -- Step 5: Set up `0`-truncations `τ_Low`, `τ_Tgt`, `τ_Bigon`, and check `res(hemiLowToHemiTgt) ≫ τ_Low = τ_Tgt`.
  let τ_G := (S.pullTrunc 1).truncEdge
  let τ_F := (S.relTrunc 0).truncEdge
  let τ_D := (S.domTrunc 0).truncEdge
  obtain ⟨eInvLow, heInvLow⟩ := exists_edge_homMk isoHemiLow.inv
  obtain ⟨τ_Low, hτLowEq⟩ := exists_edge_homMk (isoHemiLow.inv ≫ homMk τ_F)
  have hτLow : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ_Low.edge) :=
    isLocalizationMorphism_zero_of_iso_comp
      (e := eInvLow) (by rw [heInvLow]; infer_instance) (S.relTrunc 0).isLoc
      (by rw [heInvLow, hτLowEq])
  obtain ⟨eInvTgt, heInvTgt⟩ := exists_edge_homMk isoHemiTgt.inv
  obtain ⟨τ_Tgt, hτTgtEq⟩ := exists_edge_homMk (isoHemiTgt.inv ≫ homMk τ_F)
  have hτTgt : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ_Tgt.edge) :=
    isLocalizationMorphism_zero_of_iso_comp
      (e := eInvTgt) (by rw [heInvTgt]; infer_instance) (S.relTrunc 0).isLoc
      (by rw [heInvTgt, hτTgtEq])
  obtain ⟨eBigon, heBigon⟩ := exists_edge_homMk isoBigonToPull.hom
  obtain ⟨τ_Bigon, hτBigonEq⟩ := exists_edge_homMk (isoBigonToPull.hom ≫ homMk τ_G)
  have hτBigon : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τ_Bigon.edge) :=
    isLocalizationMorphism_zero_of_iso_comp
      (e := eBigon) (by rw [heBigon]; infer_instance) (S.pullTrunc 1).isLoc
      (by rw [heBigon, hτBigonEq])
  have hLowTgt : (B.hemiTgt 0).res cLow hemiLowToHemiTgt (arrowShapeMap_proj _ _ _)
      (hemiTgtBase 0) (hemiTgtBase_proj 0) hemiLowBase hemiLowBase_proj
      (arrowShapeMap_base_id _ _ _) ≫ homMk τ_Low = homMk τ_Tgt := by
    have hIsoEq : isoHemiTgt.hom ≫ (B.hemiTgt 0).res cLow hemiLowToHemiTgt (arrowShapeMap_proj _ _ _)
        (hemiTgtBase 0) (hemiTgtBase_proj 0) hemiLowBase hemiLowBase_proj
        (arrowShapeMap_base_id _ _ _) = isoHemiLow.hom := by
      dsimp only [isoHemiTgt, isoHemiLow, Iso.trans_hom, isoFibToLow,
        ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom]
      rw [Category.assoc]; congr 1
      dsimp only [EdgeLimitCone.res]
      rw [edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToHemiTgt_comp_hemiTgtToFibArrow _ _ _ _ _ _ _ _
    rw [hτLowEq, hτTgtEq, ← Category.assoc]
    refine congrArg (· ≫ homMk τ_F) ?_
    apply (cancel_epi isoHemiTgt.hom).1
    rw [← Category.assoc, hIsoEq, Iso.hom_inv_id, Iso.hom_inv_id]
  have hBotComm : homMk eBot ≫ homMk τ_D = homMk τ_Tgt ≫ homMk (S.iMap 0).edge := by
    have hRawI : isoHemiTgt.hom ≫ homMk eBot = B.rawI 0 := by rw [heBot]; exact Category.assoc _ _ _
    have h0 : homMk eBot = isoHemiTgt.inv ≫ B.rawI 0 := by
      rw [← hRawI, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [h0, Category.assoc, ← truncPointedMorphism_comm (S.relTrunc 0) (S.domTrunc 0) (B.rawI 0),
      ← Category.assoc, ← hτTgtEq]; rfl
  have hRightComm : homMk eRight ≫ homMk τ_D = homMk τ_Low ≫ homMk (S.iMap 0).edge := by
    have hRawI : isoHemiLow.hom ≫ homMk eRight = B.rawI 0 := by
      dsimp only [isoHemiLow, Iso.trans_hom, isoFibToLow, asIso_hom, ArrowConeBundle.rawI,
        ArrowConeBundle.fibArrowToHemiTgtIso]
      rw [heRight, Category.assoc]; congr 1
      dsimp only [EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ domToHemiLow_comp_hemiLowToFibArrow _ _ _ _ _ _ _ _
    have h0 : homMk eRight = isoHemiLow.inv ≫ B.rawI 0 := by
      rw [← hRawI, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [h0, Category.assoc, ← truncPointedMorphism_comm (S.relTrunc 0) (S.domTrunc 0) (B.rawI 0),
      ← Category.assoc, ← hτLowEq]; rfl
  -- Step 6: Construct `P = G × F` (`prodObj`), `prodIso : prodObj ≅ G ⊗ F`, `φ_prod : cAct ⟶ P`,
  -- `act : P ⟶ F`, `orbitMap`, and prove `hφProdLoc`, `hInv`, `horbitEpi`, `hUnit`, `hDelta`.
  obtain ⟨toTermG, _⟩ := exists_edge_homMk (hTerm.from (HomotopyCategory.mk G.obj))
  obtain ⟨toTermF, _⟩ := exists_edge_homMk (hTerm.from (HomotopyCategory.mk F.obj))
  obtain ⟨prodObj, prG, prF, prodSquare, prodIsPullback, prodSides⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration toTermG toTermF
  obtain ⟨wProd, -⟩ := exists_edge_homMk (homMk toTermF ≫ homMk G.point)
  -- Build `prodIso : HomotopyCategory.mk prodObj ≅ G ⊗ F` from `prodIsPullback`.
  obtain ⟨pInv, hpInvG, hpInvF⟩ := prodIsPullback.exists_hom
    prodSides.left prodSides.top prodSides.bottom prodSides.right
    (fst (HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj))
    (snd (HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj)) (hTerm.hom_ext _ _)
  let prodIso : HomotopyCategory.mk prodObj ≅
      HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj :=
    { hom := lift (homMk prG) (homMk prF)
      inv := pInv
      hom_inv_id := hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides
        hG0 hF0 ht0 wProd (hTerm.hom_ext _ _)
        (by rw [Category.assoc, hpInvG, lift_fst, Category.id_comp])
        (by rw [Category.assoc, hpInvF, lift_snd, Category.id_comp])
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, hpInvG, Category.id_comp]
        · rw [Category.assoc, lift_snd, hpInvF, Category.id_comp] }
  obtain ⟨φProdHom, hφProdG, hφProdF⟩ := prodIsPullback.exists_hom
    prodSides.left prodSides.top prodSides.bottom prodSides.right
    (homMk pLeft ≫ homMk τ_G) (homMk pTop ≫ homMk τ_Low) (hTerm.hom_ext _ _)
  obtain ⟨φ_prod, hφProdEq⟩ := exists_edge_homMk φProdHom
  rw [← hφProdEq] at hφProdG hφProdF
  have hφProdLoc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm φ_prod.edge) := by
    let hTermLow := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinLowPt).isTerminal_homotopyCategory.some
    obtain ⟨toG', -⟩ := exists_edge_homMk (hTermLow.from (HomotopyCategory.mk G.obj))
    obtain ⟨toF', -⟩ := exists_edge_homMk (hTermLow.from (HomotopyCategory.mk F.obj))
    obtain ⟨ptG', -⟩ := exists_edge_homMk
      (hTerm.from (HomotopyCategory.mk (cLowPt.eval lowPointBase lowPointBase_proj)) ≫ homMk G.point)
    obtain ⟨P', prG', prF', sP', hsP', hP'⟩ :=
      exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration toG' toF'
    obtain ⟨φ'Hom, hφ'G, hφ'F⟩ := hsP'.exists_hom hP'.left hP'.top hP'.bottom hP'.right
      (homMk pLeft ≫ homMk τ_G) (homMk pTop ≫ homMk τ_Low) (hTermLow.hom_ext _ _)
    obtain ⟨φ', hφ'Eq⟩ := exists_edge_homMk φ'Hom
    rw [← hφ'Eq] at hφ'G hφ'F
    have hφ'Loc := isLocalizationMorphism_zero_of_product_map hE hFinLowPt (S.pullTrunc 1).isLoc
      hτLow hPbProdRaw hSidesProd hsP' hP' ptG' hφ'G hφ'F
    obtain ⟨αHom, hαG, hαF⟩ := prodIsPullback.exists_hom
      prodSides.left prodSides.top prodSides.bottom prodSides.right
      (homMk prG') (homMk prF') (hTerm.hom_ext _ _)
    obtain ⟨βHom, hβG, hβF⟩ := hsP'.exists_hom hP'.left hP'.top hP'.bottom hP'.right
      (homMk prG) (homMk prF) (hTermLow.hom_ext _ _)
    obtain ⟨wP', -⟩ := exists_edge_homMk (homMk toF' ≫ homMk ptG')
    have hαβ : αHom ≫ βHom = 𝟙 _ :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE hsP' hP' hG0 hF0
        (isTruncatedObject_zero_of_isFinal hFinLowPt) wP' (hTermLow.hom_ext _ _)
        (by rw [Category.assoc, hβG, hαG, Category.id_comp])
        (by rw [Category.assoc, hβF, hαF, Category.id_comp])
    have hβα : βHom ≫ αHom = 𝟙 _ :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _)
        (by rw [Category.assoc, hαG, hβG, Category.id_comp])
        (by rw [Category.assoc, hαF, hβF, Category.id_comp])
    obtain ⟨α, hαEq⟩ := exists_edge_homMk αHom
    have hαIso : IsIso (homMk α) := ⟨βHom, by rw [hαEq]; exact hαβ, by rw [hαEq]; exact hβα⟩
    have hComp : homMk φ' ≫ homMk α = homMk φ_prod :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _)
        (by rw [Category.assoc, hαEq, hαG, hφ'G, hφProdG])
        (by rw [Category.assoc, hαEq, hαF, hφ'F, hφProdF])
    exact isLocalizationMorphism_zero_of_comp_iso hφ'Loc hαIso hComp
  obtain ⟨actHom0, hactEq⟩ :=
    ((isLocalizationMorphism_zero_iff_bijective φ_prod).1 hφProdLoc).2 F.obj hF0 |>.2
      (homMk eLeft ≫ homMk τ_Tgt)
  dsimp only at hactEq
  obtain ⟨act, hactEdge⟩ := exists_edge_homMk actHom0
  rw [← hactEdge] at hactEq
  have hInv : homMk act ≫ homMk (S.iMap 0).edge = homMk prF ≫ homMk (S.iMap 0).edge := by
    apply ((isLocalizationMorphism_zero_iff_bijective φ_prod).1 hφProdLoc).2 D.obj hD0 |>.1
    dsimp only
    rw [← Category.assoc, hactEq, Category.assoc, ← hBotComm, ← Category.assoc,
      hSidesPair.homMk_comp_eq, Category.assoc, hRightComm, ← Category.assoc, ← hpTopEq,
      ← hφProdF, Category.assoc]
  obtain ⟨pairObj, pairFst, pairSnd, pairSquare, pairIsPullback, pairSides⟩ :=
    exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration
      (S.iMap 0).edge (S.iMap 0).edge
  obtain ⟨orbitHom, horbitFst, horbitSnd⟩ := pairIsPullback.exists_hom
    pairSides.left pairSides.top pairSides.bottom pairSides.right
    (homMk prF) (homMk act) hInv.symm
  obtain ⟨orbitMap, horbitEq⟩ := exists_edge_homMk orbitHom
  rw [← horbitEq] at horbitFst horbitSnd
  have horbitEpi : IsEffectiveEpimorphism orbitMap := by
    obtain ⟨ψ, hψEq⟩ := exists_edge_homMk (homMk φ_prod ≫ homMk orbitMap)
    have hψ1 : homMk ψ ≫ homMk pairFst = homMk eTop ≫ homMk τ_Low := by
      rw [hψEq, Category.assoc, horbitFst, hφProdF, hpTopEq]
    have hψ2 : homMk ψ ≫ homMk pairSnd = homMk eLeft ≫ homMk τ_Tgt := by
      rw [hψEq, Category.assoc, horbitSnd, hactEq]
    have hψEpi : IsEffectiveEpimorphism ψ :=
      isEffectiveEpimorphism_selfPullback_truncation hE hτLow hτTgt (S.domTrunc 0).isLoc
        hRightComm hBotComm ((isPullbackSquare_swap sqPairRaw).2 hPbPairRaw)
        hSidesPair.swapSelfProduct pairIsPullback pairSides hψ1 hψ2
    exact hE.connectivityAmbient.isEffectiveEpimorphism_of_comp hψEq.symm hψEpi
  have hUnit : ∀ (u : Edge F.obj prodObj),
      homMk u ≫ homMk prG = homMk toTermF ≫ homMk G.point →
      homMk u ≫ homMk prF = 𝟙 _ →
      homMk u ≫ homMk act = 𝟙 _ := fun u huG huF ↦ by
    apply ((isLocalizationMorphism_zero_iff_bijective τ_F).1 (S.relTrunc 0).isLoc).2 F.obj hF0 |>.1
    dsimp only; rw [Category.comp_id]
    let α : HomotopyCategory.mk (B.fibJoinVertex 0) ⟶
        HomotopyCategory.mk (cAct.eval degZeroActBase degZeroActBase_proj) :=
      (B.fibJoinToArrowIso 0).hom ≫
        (B.fibArrow 0).res cAct actToFibArrow
          (by unfold actToFibArrow; exact arrowShapeMap_proj _ _ _)
          (fibArrowBase 0) (fibArrowBase_proj 0) degZeroActBase degZeroActBase_proj
          actToFibArrow_base
    have hαG : α ≫ homMk pLeft = hTerm.from _ ≫ (B.pull 1).basePointHom (pullBase 1) (pullBase_proj 1) := by
      let φ₁ : pullShape.{u + 1} 1 ⟶ idArrowShape.{u + 1} :=
        arrowShapeMap (i' := SSet.const (boundaryLastVertex 1)) (i := 𝟙 (Δ[0] : SSet.{u + 1}))
          (𝟙 (Δ[0] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Sphere 0))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
      let φ₂ : idArrowShape.{u + 1} ⟶ fibArrowShape.{u + 1} 0 :=
        arrowShapeMap (i' := 𝟙 (Δ[0] : SSet.{u + 1}))
          (i := stdSimplex.isTerminalObj₀.from (Equator 0))
          (SSet.const (boundaryLastVertex 0)) (𝟙 (Δ[0] : SSet.{u + 1}))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
      have hφ₁v : φ₁.app (op ⦋0⦌) (pullBase 1) = idArrowBase := arrowShapeMap_base_id _ _ _
      have hφ₂v : φ₂.app (op ⦋0⦌) idArrowBase = fibArrowBase 0 := arrowShapeMap_base_const _ _ _
      have hFac : α ≫ homMk pLeft =
          ((B.fibJoinToArrowIso 0).hom ≫
            (B.fibArrow 0).res cId φ₂ (arrowShapeMap_proj _ _ _)
              (fibArrowBase 0) (fibArrowBase_proj 0) idArrowBase idArrowBase_proj hφ₂v) ≫
          cId.res (B.pull 1) φ₁ (arrowShapeMap_proj _ _ _)
            idArrowBase idArrowBase_proj (pullBase 1) (pullBase_proj 1) hφ₁v := by
        dsimp only [α]; rw [hpLeft, Category.assoc, Category.assoc]; congr 1
        dsimp only [EdgeLimitCone.res]; rw [edgeConeResMap_comp, edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ pullToAct_comp_actToFibArrow _ _ _ _ _ _ _ _
      rw [hFac]
      exact comp_eq_terminal_basePoint hFinId _ _ _ (cId.basePointHom idArrowBase idArrowBase_proj)
        (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hαLow : α ≫ homMk pTop = isoHemiLow.hom := by
      dsimp only [α, isoHemiLow, Iso.trans_hom, isoFibToLow, asIso_hom]
      rw [hpTop, Category.assoc]; congr 1
      dsimp only [EdgeLimitCone.res]; rw [edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToAct_comp_actToFibArrow _ _ _ _ _ _ _ _
    have hαTgt : α ≫ homMk eLeft = isoHemiTgt.hom := by
      dsimp only [α, isoHemiTgt, Iso.trans_hom, ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom]
      rw [heLeft, Category.assoc]; congr 1
      dsimp only [EdgeLimitCone.res]; rw [edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ hemiTgtToAct_comp_actToFibArrow _ _ _ _ _ _ _ _
    have hαProd : α ≫ homMk φ_prod = homMk τ_F ≫ homMk u := by
      refine hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _) ?_ ?_
      · rw [Category.assoc, hφProdG, ← Category.assoc, hαG, Category.assoc,
          ← EdgeLimitCone.homMk_basePointEdge, (S.pullTrunc 1).comm,
          Category.assoc, huG, ← Category.assoc,
          hTerm.hom_ext (homMk τ_F ≫ homMk toTermF) (hTerm.from _)]
      · rw [Category.assoc, hφProdF, ← Category.assoc, hαLow, hτLowEq, Iso.hom_inv_id_assoc,
          Category.assoc, huF, Category.comp_id]
    rw [← Category.assoc, ← hαProd, Category.assoc, hactEq, ← Category.assoc, hαTgt,
      hτTgtEq, Iso.hom_inv_id_assoc]
  have hDelta : ∀ (u : Edge G.obj prodObj),
      homMk u ≫ homMk prG = 𝟙 _ →
      homMk u ≫ homMk prF = homMk toTermG ≫ homMk F.point →
      homMk u ≫ homMk act = homMk (S.δMap 0).edge := fun u huG huF ↦ by
    apply ((isLocalizationMorphism_zero_iff_bijective τ_G).1 (S.pullTrunc 1).isLoc).2 F.obj hF0 |>.1
    dsimp only
    let β : HomotopyCategory.mk (B.pullVertex 1) ⟶
        HomotopyCategory.mk (cAct.eval degZeroActBase degZeroActBase_proj) :=
      (B.hemiSrcToPullIso 0).inv ≫
        (B.hemiSrc 0).res cAct actToHemiSrc
          (by unfold actToHemiSrc; exact arrowShapeMap_proj _ _ _)
          (hemiSrcBase 0) (hemiSrcBase_proj 0) degZeroActBase degZeroActBase_proj
          actToHemiSrc_base
    have hβG : β ≫ homMk pLeft = 𝟙 _ := by
      dsimp only [β]; rw [hpLeft, Category.assoc]
      have hRes : (B.hemiSrc 0).res cAct actToHemiSrc
            (by unfold actToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase 0) (hemiSrcBase_proj 0) degZeroActBase degZeroActBase_proj
            actToHemiSrc_base ≫
          cAct.res (B.pull 1) pullToAct
            (by unfold pullToAct; exact arrowShapeMap_proj _ _ _)
            degZeroActBase degZeroActBase_proj (pullBase 1) (pullBase_proj 1) pullToAct_base =
          (B.hemiSrcToPullIso 0).hom := by
        dsimp only [EdgeLimitCone.res, ArrowConeBundle.hemiSrcToPullIso, asIso_hom]
        rw [edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ pullToAct_comp_actToHemiSrc _ _ _ _ _ _ _ _
      rw [hRes, Iso.inv_hom_id]
    have hβLow : β ≫ homMk pTop = hTerm.from _ ≫ cLow.basePointHom hemiLowBase hemiLowBase_proj := by
      let l₀ : (Lower.{u + 1} 0) _⦋0⦌ := (equatorLower 0).app (op ⦋0⦌) (boundaryLastVertex 0)
      let v₀ := (arrowShapeZero (𝟙 (Lower.{u + 1} 0))).app (op ⦋0⦌) l₀
      have hv₀ : (arrowShapeProj (𝟙 (Lower.{u + 1} 0))).app (op ⦋0⦌) v₀ =
          stdSimplex.obj₀Equiv.symm 0 := arrowShapeProj_zero_app _ _
      let φ₁ : hemiLowShape.{u + 1} ⟶ arrowShape (𝟙 (Lower.{u + 1} 0)) :=
        arrowShapeMap (i' := equatorLower 0) (i := 𝟙 (Lower 0))
          (equatorLower 0) (𝟙 (Lower 0)) (by simp)
      let φ₂ : arrowShape (𝟙 (Lower.{u + 1} 0)) ⟶ hemiSrcShape.{u + 1} 0 :=
        arrowShapeMap (i' := 𝟙 (Lower 0)) (i := lowerSphere 0)
          (𝟙 (Lower 0)) (lowerSphere 0) (by simp)
      have hφ₁v : φ₁.app (op ⦋0⦌) hemiLowBase = v₀ :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (arrowShapeZero_map (i' := equatorLower.{u + 1} 0)
            (i := 𝟙 (Lower.{u + 1} 0)) (equatorLower 0) (𝟙 (Lower 0)) (by simp)) (op ⦋0⦌))
          (boundaryLastVertex 0)
      have hφ₂v : φ₂.app (op ⦋0⦌) v₀ = hemiSrcBase 0 :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Lower.{u + 1} 0))
            (i := lowerSphere.{u + 1} 0) (𝟙 (Lower 0)) (lowerSphere 0) (by simp)) (op ⦋0⦌)) l₀
      have hFac : β ≫ homMk pTop =
          ((B.hemiSrcToPullIso 0).inv ≫
            (B.hemiSrc 0).res cLowerId φ₂ (arrowShapeMap_proj _ _ _)
              (hemiSrcBase 0) (hemiSrcBase_proj 0) v₀ hv₀ hφ₂v) ≫
          cLowerId.res cLow φ₁ (arrowShapeMap_proj _ _ _)
            v₀ hv₀ hemiLowBase hemiLowBase_proj hφ₁v := by
        dsimp only [β]; rw [hpTop, Category.assoc, Category.assoc]; congr 1
        dsimp only [EdgeLimitCone.res]; rw [edgeConeResMap_comp, edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToAct_comp_actToHemiSrc _ _ _ _ _ _ _ _
      rw [hFac]
      have hFinLower : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (cLowerId.eval v₀ hv₀) :=
        isFinal_edgeConeEval_of_leftAnodyneVertex f
          (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Equator 0))
          (leftAnodyneExtensions_simplicialJoinInl_point (Equator 0))
          l₀ cLowerId.cone cLowerId.base_eq cLowerId.isLimit
      exact comp_eq_terminal_basePoint hFinLower _ _ _ (cLowerId.basePointHom v₀ hv₀)
        (edgeConeBasePoint_comp_resMap f _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hLowBP : cLow.basePointHom hemiLowBase hemiLowBase_proj ≫ homMk τ_Low = homMk F.point := by
      have hBP : (B.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) ≫ isoHemiLow.hom =
          cLow.basePointHom hemiLowBase hemiLowBase_proj := by
        dsimp only [isoHemiLow, Iso.trans_hom, ArrowConeBundle.fibJoinToArrowIso, isoFibToLow,
          asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
        rw [← Category.assoc, edgeConeBasePoint_comp_resMap, edgeConeBasePoint_comp_resMap]
      rw [hτLowEq, ← hBP, Category.assoc, Iso.hom_inv_id_assoc,
        ← EdgeLimitCone.homMk_basePointEdge]
      exact (S.relTrunc 0).comm
    have hβProd : β ≫ homMk φ_prod = homMk τ_G ≫ homMk u := by
      refine hom_ext_of_isPullbackSquare_zeroTruncated hE prodIsPullback prodSides hG0 hF0 ht0
        wProd (hTerm.hom_ext _ _) ?_ ?_
      · rw [Category.assoc, hφProdG, ← Category.assoc, hβG, Category.id_comp,
          Category.assoc, huG, Category.comp_id]
      · rw [Category.assoc, hφProdF, ← Category.assoc, hβLow, Category.assoc, hLowBP,
          Category.assoc, huF, ← Category.assoc,
          hTerm.hom_ext (homMk τ_G ≫ homMk toTermG) (hTerm.from _)]
    have hβAct : β ≫ homMk eLeft ≫ homMk τ_Tgt = B.rawδ 0 ≫ homMk τ_F := by
      have hMid : (B.hemiSrc 0).res cAct actToHemiSrc
            (by unfold actToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase 0) (hemiSrcBase_proj 0) degZeroActBase degZeroActBase_proj
            actToHemiSrc_base ≫
          cAct.res (B.hemiTgt 0) hemiTgtToAct
            (by unfold hemiTgtToAct; exact arrowShapeMap_proj _ _ _)
            degZeroActBase degZeroActBase_proj (hemiTgtBase 0) (hemiTgtBase_proj 0)
            hemiTgtToAct_base =
          (B.hemiSrc 0).res (B.hemiTgt 0) (hemiTgtToHemiSrc 0)
            (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase 0) (hemiSrcBase_proj 0) (hemiTgtBase 0) (hemiTgtBase_proj 0)
            (hemiTgtToHemiSrc_base 0) := by
        dsimp only [EdgeLimitCone.res]; rw [edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ hemiTgtToAct_comp_actToHemiSrc _ _ _ _ _ _ _ _
      rw [hτTgtEq, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ homMk τ_F) ?_
      dsimp only [β, isoHemiTgt, Iso.trans_inv, ArrowConeBundle.rawδ]
      rw [heLeft, Category.assoc, Category.assoc, reassoc_of% hMid]
    rw [← Category.assoc, ← hβProd, Category.assoc, hactEq, hβAct]
    exact (truncPointedMorphism_comm (S.pullTrunc 1) (S.relTrunc 0) (B.rawδ 0) _).symm
  -- Step 7 (Theorem A): Build the `0`-truncation `φ_act2 : cAct2 ⟶ (G ⊗ G) ⊗ F` and prove `right_mul_law`!
  have hRightMul :
      let actHom : HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj ⟶
          HomotopyCategory.mk F.obj := prodIso.inv ≫ homMk act
      (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫ actHom =
        lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) ≫ actHom := by
    let actHom : HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk F.obj ⟶
        HomotopyCategory.mk F.obj := prodIso.inv ≫ homMk act
    -- Construct `P2 = G × prodObj` over `cUpPt` and the `0`-truncation `φ_act2 : cAct2 ⟶ P2`.
    let hTermUp := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinUpPt).isTerminal_homotopyCategory.some
    obtain ⟨toGUp, -⟩ := exists_edge_homMk (hTermUp.from (HomotopyCategory.mk G.obj))
    obtain ⟨toPUp, -⟩ := exists_edge_homMk (hTermUp.from (HomotopyCategory.mk prodObj))
    obtain ⟨ptGUp, -⟩ := exists_edge_homMk
      (hTerm.from (HomotopyCategory.mk (cUpPt.eval upperPointBase upperPointBase_proj)) ≫ homMk G.point)
    obtain ⟨P2, prG2, prP, sP2, hsP2, hP2⟩ :=
      exists_isPullbackSquare_isSquareWithSides hE.connectivityAmbient.isCartesianFibration toGUp toPUp
    obtain ⟨φ2Hom, hφ2G, hφ2P⟩ := hsP2.exists_hom hP2.left hP2.top hP2.bottom hP2.right
      (homMk qLeft ≫ homMk τ_Bigon) (homMk qTop ≫ homMk φ_prod) (hTermUp.hom_ext _ _)
    obtain ⟨φ2, hφ2Eq⟩ := exists_edge_homMk φ2Hom
    rw [← hφ2Eq] at hφ2G hφ2P
    have hφ2Loc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm φ2.edge) :=
      isLocalizationMorphism_zero_of_product_map hE hFinUpPt hτBigon hφProdLoc
        hPbAct2Raw hSidesAct2 hsP2 hP2 ptGUp hφ2G hφ2P
    -- Build iso `eP2 : HomotopyCategory.mk P2 ≅ (G ⊗ G) ⊗ F` via `(g₁, g₂, x) ↔ (g₂, (g₁, x))`.
    let eP2Hom : HomotopyCategory.mk P2 ⟶
        (HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk G.obj) ⊗ HomotopyCategory.mk F.obj :=
      lift (lift (homMk prP ≫ homMk prG) (homMk prG2)) (homMk prP ≫ homMk prF)
    obtain ⟨eP2Inv, heP2G, heP2P⟩ := hsP2.exists_hom hP2.left hP2.top hP2.bottom hP2.right
      (fst (HomotopyCategory.mk G.obj ⊗ HomotopyCategory.mk G.obj) (HomotopyCategory.mk F.obj) ≫
        snd (HomotopyCategory.mk G.obj) (HomotopyCategory.mk G.obj))
      (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ prodIso.inv) (hTermUp.hom_ext _ _)
    have hP0 : IsTruncatedObject 0 prodObj :=
      ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ φ_prod).1 hφProdLoc).1
    obtain ⟨wP2, -⟩ := exists_edge_homMk (homMk toPUp ≫ homMk ptGUp)
    have hP2InvHom : eP2Inv ≫ eP2Hom = 𝟙 _ := by
      have h1 : prodIso.inv ≫ homMk prG = fst _ _ := by
        have := congrArg (prodIso.inv ≫ ·) (show prodIso.hom ≫ fst _ _ = homMk prG from lift_fst _ _)
        simpa only [Iso.inv_hom_id_assoc] using this.symm
      have h2 : prodIso.inv ≫ homMk prF = snd _ _ := by
        have := congrArg (prodIso.inv ≫ ·) (show prodIso.hom ≫ snd _ _ = homMk prF from lift_snd _ _)
        simpa only [Iso.inv_hom_id_assoc] using this.symm
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [eP2Hom, Category.assoc, lift_fst]
          rw [← Category.assoc eP2Inv, heP2P, Category.assoc, h1, lift_fst, Category.id_comp]
        · simp only [eP2Hom, Category.assoc, lift_fst, lift_snd, heP2G, Category.id_comp]
      · simp only [eP2Hom, Category.assoc, lift_snd]
        rw [← Category.assoc eP2Inv, heP2P, Category.assoc, h2, lift_snd, Category.id_comp]
    have hP2HomInv : eP2Hom ≫ eP2Inv = 𝟙 _ :=
      hom_ext_of_isPullbackSquare_zeroTruncated hE hsP2 hP2 hG0 hP0
        (isTruncatedObject_zero_of_isFinal hFinUpPt) wP2 (hTermUp.hom_ext _ _)
        (by rw [Category.assoc, heP2G]; simp [eP2Hom])
        (by
          rw [Category.assoc, heP2P, ← Category.assoc]
          have hLift : eP2Hom ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
              homMk prP ≫ prodIso.hom := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [eP2Hom, prodIso]
          rw [hLift, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
    -- Precompose with the `0`-truncation `homMk φ2 ≫ eP2Hom : cAct2 ⟶ (G ⊗ G) ⊗ F`!
    have : IsIso eP2Hom := ⟨eP2Inv, hP2HomInv, hP2InvHom⟩
    apply (cancel_epi eP2Hom).1
    apply ((isLocalizationMorphism_zero_iff_bijective φ2).1 hφ2Loc).2 F.obj hF0 |>.1
    dsimp only
    -- Compute the three coordinates `g₁, g₂, x` of `homMk φ2 ≫ eP2Hom`!
    let rAct1 := cAct2.res cAct actToAct2_1 (arrowShapeMap_proj _ _ _)
      act2ShapeBase act2ShapeBase_proj degZeroActBase degZeroActBase_proj hAct1Base
    let rAct2 := cAct2.res cAct actToAct2_2 (arrowShapeMap_proj _ _ _)
      act2ShapeBase act2ShapeBase_proj degZeroActBase degZeroActBase_proj hAct2Base
    let rAct12 := cAct2.res cAct actToAct2_12 (arrowShapeMap_proj _ _ _)
      act2ShapeBase act2ShapeBase_proj degZeroActBase degZeroActBase_proj hAct12Base
    let rPullAct2 := cAct2.res cPullAct2 pullAct2ToAct2 (arrowShapeMap_proj _ _ _)
      act2ShapeBase act2ShapeBase_proj pullAct2Base pullAct2Base_proj hPullAct2Act2Base
    have hg1 : homMk φ2 ≫ homMk prP ≫ homMk prG =
        rPullAct2 ≫ cPullAct2.res (B.pull 1) pullToPullAct2_1 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) ≫ homMk τ_G := by
      rw [← Category.assoc, hφ2P, Category.assoc, hφProdG, hqTop, hpLeft, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (· ≫ homMk τ_G) ?_
      dsimp only [rPullAct2, EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ pullToPullAct2_1_comp_pullAct2ToAct2.symm _ _ _ _ _ _ _ _
    have hg2 : homMk φ2 ≫ homMk prG2 =
        rPullAct2 ≫ cPullAct2.res (B.pull 1) pullToPullAct2_2 (arrowShapeMap_proj _ _ _)
          pullAct2Base pullAct2Base_proj (pullBase 1) (pullBase_proj 1)
          (arrowShapeMap_base_id _ _ _) ≫ homMk τ_G := by
      rw [hφ2G, hτBigonEq, hqLeft, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ homMk τ_G) ?_
      dsimp only [rPullAct2, isoBigonToPull, asIso_hom, EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _
        (pullToBigonPull_comp_bigonPullToAct2.trans pullToPullAct2_2_comp_pullAct2ToAct2.symm)
        _ _ _ _ _ _ _ _
    have hg2' : homMk φ2 ≫ homMk prG2 = rAct2 ≫ homMk pLeft ≫ homMk τ_G := by
      rw [hg2, hpLeft, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ homMk τ_G) ?_
      dsimp only [rPullAct2, rAct2, EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ pullToPullAct2_2_comp_pullAct2ToAct2 _ _ _ _ _ _ _ _
    have hg12 : lift (homMk φ2 ≫ homMk prP ≫ homMk prG) (homMk φ2 ≫ homMk prG2) ≫
          μ[HomotopyCategory.mk G.obj] = rAct12 ≫ homMk pLeft ≫ homMk τ_G := by
      rw [hg1, hg2, ← comp_lift_assoc, ← hMulAct2, hpLeft, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ homMk τ_G) ?_
      dsimp only [rPullAct2, rAct12, EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ pullToPullAct2_12_comp_pullAct2ToAct2 _ _ _ _ _ _ _ _
    have hx1 : homMk φ2 ≫ homMk prP ≫ homMk prF = rAct1 ≫ homMk pTop ≫ homMk τ_Low := by
      rw [← Category.assoc, hφ2P, Category.assoc, hφProdF, hqTop]
    have hx12 : homMk φ2 ≫ homMk prP ≫ homMk prF = rAct12 ≫ homMk pTop ≫ homMk τ_Low := by
      rw [hx1, hpTop, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ homMk τ_Low) ?_
      dsimp only [rAct1, rAct12, EdgeLimitCone.res]
      rw [edgeConeResMap_comp, edgeConeResMap_comp]
      exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToAct_comp_actToAct2_12.symm _ _ _ _ _ _ _ _
    have hProdAct : ∀ (r : HomotopyCategory.mk (cAct2.eval act2ShapeBase act2ShapeBase_proj) ⟶
          HomotopyCategory.mk (cAct.eval degZeroActBase degZeroActBase_proj)),
        lift (r ≫ homMk pLeft ≫ homMk τ_G) (r ≫ homMk pTop ≫ homMk τ_Low) ≫ actHom =
        r ≫ homMk eLeft ≫ homMk τ_Tgt := fun r ↦ by
      have hLiftEq : lift (r ≫ homMk pLeft ≫ homMk τ_G) (r ≫ homMk pTop ≫ homMk τ_Low) =
          r ≫ homMk φ_prod ≫ prodIso.hom := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, Category.assoc, Category.assoc, lift_fst, hφProdG]
        · rw [lift_snd, Category.assoc, Category.assoc, lift_snd, hφProdF]
      rw [hLiftEq, Category.assoc, Category.assoc]
      dsimp only [actHom]
      rw [Iso.hom_inv_id_assoc, hactEq]
    -- Compute LHS after `homMk φ2 ≫ eP2Hom`!
    have hLHS : homMk φ2 ≫ eP2Hom ≫ (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) ≫
          actHom = rAct12 ≫ homMk eLeft ≫ homMk τ_Tgt := by
      rw [← Category.assoc eP2Hom, ← Category.assoc (homMk φ2)]
      have h1 : homMk φ2 ≫ eP2Hom ≫ (μ[HomotopyCategory.mk G.obj] ▷ HomotopyCategory.mk F.obj) =
          lift (rAct12 ≫ homMk pLeft ≫ homMk τ_G) (rAct12 ≫ homMk pTop ≫ homMk τ_Low) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, whiskerRight_fst, ← Category.assoc eP2Hom]
          dsimp only [eP2Hom]
          rw [lift_fst, comp_lift_assoc, lift_fst]
          exact hg12
        · rw [Category.assoc, Category.assoc, whiskerRight_snd]
          dsimp only [eP2Hom]
          rw [lift_snd, lift_snd]
          exact hx12
      rw [h1]
      exact hProdAct rAct12
    -- Compute RHS after `homMk φ2 ≫ eP2Hom`!
    have hRHS : homMk φ2 ≫ eP2Hom ≫
          lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) ≫ actHom =
        rAct2 ≫ homMk eLeft ≫ homMk τ_Tgt := by
      have hInner : homMk φ2 ≫ eP2Hom ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom =
          rAct2 ≫ homMk pTop ≫ homMk τ_Low := by
        rw [← Category.assoc eP2Hom (lift _ _) actHom, ← Category.assoc (homMk φ2)]
        have h1 : homMk φ2 ≫ eP2Hom ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
            lift (rAct1 ≫ homMk pLeft ≫ homMk τ_G) (rAct1 ≫ homMk pTop ≫ homMk τ_Low) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, Category.assoc, lift_fst, ← Category.assoc eP2Hom]
            dsimp only [eP2Hom]
            rw [lift_fst, lift_fst, lift_fst, ← Category.assoc (homMk φ2), hφ2P,
              Category.assoc, hφProdG, hqTop]
          · rw [Category.assoc, Category.assoc, lift_snd]
            dsimp only [eP2Hom]
            rw [lift_snd, lift_snd]
            exact hx1
        rw [h1, hProdAct rAct1, ← hLowTgt, ← Category.assoc, ← Category.assoc, heLeft, hpTop,
          ← Category.assoc rAct2]
        refine congrArg (· ≫ homMk τ_Low) ?_
        dsimp only [rAct1, rAct2, EdgeLimitCone.res]
        rw [edgeConeResMap_comp, edgeConeResMap_comp, edgeConeResMap_comp]
        exact edgeConeResMap_congr f _ _ _ _ _ hemiLowToAct_comp_actToAct2_2.symm _ _ _ _ _ _ _ _
      rw [← Category.assoc eP2Hom, ← Category.assoc (homMk φ2)]
      have hOuter : homMk φ2 ≫ eP2Hom ≫
            lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) =
          lift (rAct2 ≫ homMk pLeft ≫ homMk τ_G) (rAct2 ≫ homMk pTop ≫ homMk τ_Low) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, lift_fst, ← Category.assoc eP2Hom]
          dsimp only [eP2Hom]
          rw [lift_fst, lift_snd, lift_fst]
          exact hg2'
        · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
          exact hInner
      rw [hOuter]
      exact hProdAct rAct2
    rw [hLHS, hRHS, heLeft, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ homMk τ_Tgt) ?_
    dsimp only [rAct12, rAct2, EdgeLimitCone.res]
    rw [edgeConeResMap_comp, edgeConeResMap_comp]
    exact edgeConeResMap_congr f _ _ _ _ _ hemiTgtToAct_comp_actToAct2_12 _ _ _ _ _ _ _ _
  -- Step 8: Assemble `PointedDegreeZeroGroupAction (S.δMap 0) (S.iMap 0)`!
  exact ⟨
    { action :=
        { prodObj := prodObj
          prG := prG
          prF := prF
          toTermG := toTermG
          toTermF := toTermF
          prodSquare := prodSquare
          prodIsPullback := prodIsPullback
          prodSides := prodSides
          pairObj := pairObj
          pairFst := pairFst
          pairSnd := pairSnd
          pairSquare := pairSquare
          pairIsPullback := pairIsPullback
          pairSides := pairSides
          act := act
          unit_law := hUnit
          delta_law := hDelta
          inv_law := hInv
          orbitMap := orbitMap
          orbitMap_fst := horbitFst
          orbitMap_snd := horbitSnd
          orbit_effectiveEpi := horbitEpi }
      grpObj := grpG
      unit_eq := hUnitG
      prodIso := prodIso
      prodIso_fst := lift_fst _ _
      prodIso_snd := lift_snd _ _
      right_mul_law := hRightMul }, rfl⟩

/-- **Main theorem — Group multiplication compatibility for the degree-0 action in every ∞-topos
(HTT Remark 6.5.1.5):**
For every morphism `f : Edge x y` in an ∞-topos `X` and every realization
`S : RelativeHomotopySeq f` in `E := pointSlice X x`, there exists a full
`PointedDegreeZeroGroupAction (S.δMap 0) (S.iMap 0)` equipping `G = f^* π₁(y)` with its canonical
group object structure (unit `G.point`, compatible with `sphereEvaluationGrpObj`), proving the
right-action multiplication law `act(g₁ * g₂, x) = act(g₂, act(g₁, x))` alongside the unit law,
`δ₁`-compatibility, `i₀`-invariance, and orbit exactness — and therefore yielding the exact
left-action associativity law `(g₁ * g₂) · x = g₁ · (g₂ · x)` (`left_mul_law`) on
`leftActHom := (ι[G] ▷ F) ≫ actHom`. -/
theorem exists_pointedDegreeZeroGroupAction_of_edge_infinityTopos {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory] :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    Nonempty (PointedDegreeZeroGroupAction (S.δMap 0) (S.iMap 0)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let c := pullAct2LimitCone hX f
  obtain ⟨G, hUnit, hMul⟩ := exists_grpObj_pullObj_one_eq_mulAct2 hX S c
  obtain ⟨A, _⟩ := exists_pointedDegreeZeroGroupAction_of_grpObj hX S G hUnit c hMul
  exact ⟨A⟩

/-- **Ordinary-topos (`Disc(X_{/x})`) degree-0 group action with multiplication compatibility
and orbit exactness** in every ∞-topos `X` (HTT Remark 6.5.1.5). -/
theorem exists_pointedDegreeZeroGroupAction_discreteObjectsCategory_of_edge_infinityTopos
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} (S : RelativeHomotopySeq f)
    [CartesianMonoidalCategory
      (discreteObjectsCategory
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)))] :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    Nonempty (PointedDegreeZeroGroupActionInDisc (S.δMap 0) (S.iMap 0)
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
      (S.isTruncatedObject_pull 1) (S.isTruncatedObject_rel 0) (S.isTruncatedObject_dom 0)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEx : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX x
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    hEx.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  obtain ⟨A⟩ := exists_pointedDegreeZeroGroupAction_of_edge_infinityTopos hX S
  exact ⟨A.toDisc hEx (isFinal_overcategoryVertex_id x)
    (S.isTruncatedObject_pull 1) (S.isTruncatedObject_rel 0) (S.isTruncatedObject_dom 0)⟩

end MainGroupActionTheorems

end

end

end HigherToposTheory.RelativeHomotopySequence
