module

public import HigherToposTheory.Chapter7.CoherentHypercoverIndex
import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Finite refinement of coherent hypercover maps

A finite parameter in a completed mapping fiber factors through a finite Ex stage.
The subdivision adjunction transposes it to the original fiber, where the bounded
split refinement extends it. The stage inclusion carries that extension back to the
completed fiber, with precomposition by the same strict refinement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.CoherentHypercoverIndex

open HypercoverIndex

universe u

noncomputable section

private theorem exists_factorization {K X : SSet.{u}} [K.Finite]
    (f : K ⟶ exInfinity.obj X) :
    ∃ (n : ℕ) (g : K ⟶ (exIterate n).obj X), g ≫ (exInfinityι n).app X = f := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op K)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let : IsFinitelyPresentable.{0} K :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  exact IsFinitelyPresentable.exists_hom_of_isColimit (exInfinityIsColimit X) f

private def sdIterate (n : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  match n with
  | 0 => 𝟭 _
  | k + 1 => SSet.sd ⋙ sdIterate k

private def sdIterateAdjunction (n : ℕ) : sdIterate.{u} n ⊣ exIterate.{u} n :=
  match n with
  | 0 => Adjunction.id
  | k + 1 => SSet.sdExAdjunction.comp (sdIterateAdjunction k)

/-- Transpose a probe at the actual `Ex` stage into the original simplicial set. -/
private def stageMate (n : ℕ) (K M : SSet.{u}) :
    (K ⟶ (exIterate n).obj M) ≃ ((sdIterate n).obj K ⟶ M) :=
  ((sdIterateAdjunction n).homEquiv K M).symm

private theorem stageMate_naturality_source (n : ℕ) {K L M : SSet.{u}}
    (i : K ⟶ L) (g : L ⟶ (exIterate n).obj M) :
    stageMate n K M (i ≫ g) = (sdIterate n).map i ≫ stageMate n L M g :=
  (sdIterateAdjunction n).homEquiv_naturality_left_symm i g

private theorem stageMate_naturality_target (n : ℕ) {K M N : SSet.{u}}
    (g : K ⟶ (exIterate n).obj M) (f : M ⟶ N) :
    stageMate n K N (g ≫ (exIterate n).map f) = stageMate n K M g ≫ f :=
  (sdIterateAdjunction n).homEquiv_naturality_right_symm g f

private theorem finite_sd (K : SSet.{u}) [K.Finite] : (SSet.sd.obj K).Finite := by
  let A (s : K.N) : SSet.{u} := Δ[s.dim]
  let p : ∐ A ⟶ K := Sigma.desc fun s => SSet.yonedaEquiv.symm s.simplex
  let : Epi p := by
    simp only [p, ← SSet.Subcomplex.range_eq_top_iff, SSet.range_eq_iSup_sigma_ι,
      colimit.ι_desc, Cofan.mk_ι_app, ← SSet.N.iSup_subcomplex_eq_top,
      SSet.Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  let (s : K.N) : (SSet.sd.obj (A s)).Finite :=
    HigherToposTheory.IndCompactMappingSpaces.finite_sd_stdSimplex s.dim
  let : (SSet.sd.obj (∐ A)).Finite :=
    SSet.finite_of_iso (asIso (sigmaComparison SSet.sd A))
  exact SSet.finite_of_epi (SSet.sd.map p)

private theorem finite_sdIterate (n : ℕ) (K : SSet.{u}) [K.Finite] :
    ((sdIterate n).obj K).Finite := by
  induction n generalizing K with
  | zero => exact ‹K.Finite›
  | succ n ih =>
    let := finite_sd K
    exact ih (SSet.sd.obj K)

private theorem mono_subdivisionMap (k : ℕ) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    Mono ((sdIterate k).map i) := by
  induction k generalizing K L with
  | zero => exact ‹Mono i›
  | succ k ih =>
    let : SSet.sd.{u}.PreservesMonomorphisms :=
      preservesMonomorphisms_of_projection SSet.sdExAdjunction sdLastVertex
    let : Mono (SSet.sd.map i) := SSet.sd.map_mono i
    exact ih (SSet.sd.map i)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X}

set_option backward.isDefEq.respectTransparency false in
/-- A bounded split refinement extends any finite simplicial parameter in an actual completed
mapping fiber. The equation uses completed precomposition by that same refinement. -/
theorem exists_bounded_completed_extension (a b : KanIndex A) {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] [L.Finite] (g : K ⟶ (a ⟶[SSet.{u}] b)) :
    ∃ (j : BoundedSplitHypercover.Index J X) (r : complete (decode A j) ⟶ a)
      (h : L ⟶ (complete (decode A j) ⟶[SSet.{u}] b)),
      i ≫ h = g ≫ eHomWhiskerRight SSet.{u} r b := by
  let a₀ : Index A := a
  let b₀ : Index A := b
  let : K.Finite := SSet.finite_of_mono i
  change (K ⟶ exInfinity.obj (a₀ ⟶[SSet.{u}] b₀)) at g
  obtain ⟨k, f, hf⟩ := exists_factorization g
  let : Mono ((sdIterate k).map i) := mono_subdivisionMap k i
  let : ((sdIterate k).obj L).Finite := finite_sdIterate k L
  obtain ⟨j, r, l, hl⟩ := exists_bounded_extension a₀ b₀ ((sdIterate k).map i)
    (stageMate k K (a₀ ⟶[SSet.{u}] b₀) f)
  let M := decode A j ⟶[SSet.{u}] b₀
  let t := (stageMate k L M).symm l
  have ht : i ≫ t = f ≫ (exIterate k).map (eHomWhiskerRight SSet.{u} r b₀) := by
    apply (stageMate k K M).injective
    rw [stageMate_naturality_source, stageMate_naturality_target, Equiv.apply_symm_apply]
    exact hl
  refine ⟨j, r, t ≫ (exInfinityι k).app M, ?_⟩
  rw [HypercoverExInfinity.precomp (D := Index A) r b₀]
  rw [← Category.assoc, ht, Category.assoc, (exInfinityι k).naturality, ← Category.assoc, hf]

private abbrev cylinderInclusion (K : SSet.{u}) :
    K ⊗ (∂Δ[1] : SSet.{u}) ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
  K ◁ (boundary 1).ι

private abbrev boundaryEnd (K : SSet.{u}) (j : Fin 2) :
    K ⟶ K ⊗ (∂Δ[1] : SSet.{u}) :=
  lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K ≫ boundary.ι j)

private theorem boundaryEnd_inclusion_zero (K : SSet.{u}) :
    boundaryEnd K 1 ≫ cylinderInclusion K = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderInclusion, boundaryEnd]
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.assoc, boundary.ι_ι,
      stdSimplex.δ_one_eq_const, comp_const, SSet.ι₀_snd]

private theorem boundaryEnd_inclusion_one (K : SSet.{u}) :
    boundaryEnd K 0 ≫ cylinderInclusion K = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderInclusion, boundaryEnd]
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.assoc, boundary.ι_ι,
      stdSimplex.δ_zero_eq_const, comp_const, SSet.ι₁_snd]

private theorem boundaryFamily_end {K M : SSet.{u}} (f g : K ⟶ M) (j : Fin 2) :
    boundaryEnd K j.rev ≫ boundaryOneFamily f g = if j = 0 then f else g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have he : (boundaryEnd K j.rev).app d x = (x, boundaryEndpointSimplex j) := by
    rcases d with ⟨⟨m⟩⟩
    fin_cases j <;> rfl
  change (boundaryOneFamily f g).app d ((boundaryEnd K j.rev).app d x) = _
  rw [he]
  exact boundaryOneFamily_app_endpoint f g j x

private theorem refineTwoEndpoints (v u₀ : KanIndex A) (n : ℕ)
    (a b : (∂Δ[n + 1] : SSet.{u}) ⟶ (v ⟶[SSet.{u}] u₀)) :
    ∃ (w : KanIndex A) (r : w ⟶ v)
      (H : (∂Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (w ⟶[SSet.{u}] u₀)),
      SSet.ι₀ ≫ H = a ≫ eHomWhiskerRight SSet.{u} r u₀ ∧
      SSet.ι₁ ≫ H = b ≫ eHomWhiskerRight SSet.{u} r u₀ := by
  let K : SSet.{u} := ∂Δ[n + 1]
  let : Mono (cylinderInclusion K) := (tensorLeft K).map_mono _
  obtain ⟨j, r, H, hH⟩ :=
    exists_bounded_completed_extension v u₀ (cylinderInclusion K) (boundaryOneFamily a b)
  refine ⟨complete (decode A j), r, H, ?_, ?_⟩
  · have h₀ : boundaryEnd K 1 ≫ boundaryOneFamily a b = a := by
      simpa using boundaryFamily_end a b 0
    rw [← boundaryEnd_inclusion_zero K, Category.assoc, hH, ← Category.assoc, h₀]
  · have h₁ : boundaryEnd K 0 ≫ boundaryOneFamily a b = b := by
      simpa using boundaryFamily_end a b 1
    rw [← boundaryEnd_inclusion_one K, Category.assoc, hH, ← Category.assoc, h₁]

set_option backward.isDefEq.respectTransparency false in
/-- A sphere in the actual completed mapping fiber becomes nullhomotopic after an
original refinement over the augmentation. -/
theorem exists_refined_nullhomotopy (v u₀ : KanIndex A) (n : ℕ)
    (a : (∂Δ[n + 1] : SSet.{u}) ⟶ (v ⟶[SSet.{u}] u₀)) :
    ∃ (w : KanIndex A) (r : w ⟶ v) (b : (w ⟶[SSet.{u}] u₀) _⦋0⦌),
      Nonempty (SSet.Homotopy (a ≫ eHomWhiskerRight SSet.{u} r u₀) (SSet.const b)) := by
  let v₀ : Index A := v
  let u : Index A := u₀
  obtain ⟨j, p, t, hp, ht⟩ := BoundedSplitHypercover.exists_joint_representative_refinement J X
    v₀.obj.hom u.obj.hom (A.isHypercover _ v₀.property).1 (A.isHypercover _ u.property).1
  let z := complete (decode A j)
  let ρ : z ⟶ v := ObjectProperty.homMk (Over.homMk p hp)
  let τ : z ⟶ u₀ := ObjectProperty.homMk (Over.homMk t ht)
  let c : (z ⟶[SSet.{u}] u₀) _⦋0⦌ := completedVertex (decode A j) u τ
  obtain ⟨w, s, H, h₀, h₁⟩ :=
    refineTwoEndpoints z u₀ n (a ≫ eHomWhiskerRight SSet.{u} ρ u₀) (SSet.const c)
  let b := (eHomWhiskerRight SSet.{u} s u₀).app (op ⦋0⦌) c
  refine ⟨w, s ≫ ρ, b, ⟨{
    h := H
    h₀ := ?_
    h₁ := ?_
    rel := ((Subcomplex.isInitialBot (X := (∂Δ[n + 1] : SSet.{u}))).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _
  }⟩⟩
  · change SSet.ι₀ ≫ H = a ≫ eHomWhiskerRight SSet.{u} (s ≫ ρ) u₀
    rw [h₀, Category.assoc, eHomWhiskerRight_comp]
  · change SSet.ι₁ ≫ H = SSet.const b
    rw [h₁, SSet.const_comp]

end

end HigherToposTheory.CoherentHypercoverIndex
