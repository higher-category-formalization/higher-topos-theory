module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitPresheaf
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonNormalization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralSymmetricUnit
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# A relative cut lift of the symmetric unit

Keep the normalization stationary on the discrete set of all vertices.
This gives literal agreement with the prescribed identity labels as well as
a cylinder between the straightened transformations.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

open SimplicialPresheaf.ParameterizedTransformation

variable {K C : SSet.{u}}

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

/-- Include all vertices simultaneously. Twisting this map includes the
identity arrows, with all their degeneracies. -/
def identityIndex (K : SSet.{u}) : (Functor.const _).obj (K _⦋0⦌) ⟶ K where
  app d := K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
  naturality {d e} f := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, ← K.map_comp]
    congr 1

instance (K : SSet.{u}) : Mono (identityIndex K) := by
  have (d : SimplexCategoryᵒᵖ) : Mono ((identityIndex K).app d) := by
    apply ConcreteCategory.mono_of_injective
    apply Function.LeftInverse.injective (g := K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op)
    intro a
    change K.map _ (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op a) = _
    rw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp,
      SimplexCategory.eq_const_to_zero (_ ≫ _),
      ← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, K.map_id]
    rfl
  exact NatTrans.mono_of_mono_app _

/-- Twisting the vertex inclusion retains precisely the identities. -/
abbrev twistedIdentities (K : SSet.{u}) :
    twistedArrow ((Functor.const _).obj (K _⦋0⦌)) ⟶ twistedArrow K := tw (identityIndex K)

variable (s : twistedArrow K ⟶ twistedArrow C)

/-- On the identity index no cut equations need to be imposed. -/
theorem cutNormalized_identityIndex : CutNormalized (tw (identityIndex K) ≫ s) := by
  let t := tw (identityIndex K) ≫ s
  have e (d : SimplexCategory) (a : K _⦋0⦌) :
      t.app (op d) a = C.map (twistedCut d).op (t.app (op ⦋0⦌) a) :=
    t.naturality_apply (SimplexCategory.const d ⦋0⦌ 0).op a
  intro m d a j k r _ hk
  change C.map j.op (t.app (op d) a) = C.map k.op (t.app (op m) a)
  rw [e d a, e m a]
  conv_lhs => rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp]
  conv_rhs => rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp, hk]

/-- Extend the stationary cylinder on the entire discrete index. -/
theorem exists_stationary_normalization
    (h : ExtendsCutNormalizations (identityIndex K) s) :
    ∃ H, IsCutNormalization s H ∧
      twistedIdentities K ▷ Δ[1] ≫ H = fst _ _ ≫ twistedIdentities K ≫ s := by
  apply h
  refine ⟨?_, ?_, ?_⟩
  · rw [ι₁_fst_assoc]
  · rw [Category.assoc]
  · rw [ι₀_fst_assoc]
    exact cutNormalized_identityIndex s

variable {Z E : K ⟶ C}

/-- Retain the *particular* normalized initial face, not just some
preimage in the same component. This ensures exact readback at all
identities. -/
theorem exists_strict_identity_lift
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E)
    {H : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C} (h : IsCutNormalization s H)
    (hr : twistedIdentities K ▷ Δ[1] ≫ H = fst _ _ ≫ twistedIdentities K ≫ s) :
    ∃ p : Δ[0] ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd Z E) (mappingEndPoint s hz he)) ∧
      ∀ a : K _⦋0⦌, MappingEnd.edgeAt (p ≫ rightTransformationsToEnd Z E) (Edge.id a).edge =
        s.app (op ⦋0⦌) (Edge.id a).edge := by
  have hp : H ≫ twistedArrowProjection C = fst _ _ ≫
      prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E) := by
    rw [h.2.1]
    congr 1
    apply prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, hz, prod.lift_fst]
    · rw [Category.assoc, twistedArrowProjection_snd, he, prod.lift_snd]
  have e := congrArg (ι₀ ≫ ·) hp
  rw [ι₀_fst_assoc, ← Category.assoc] at e
  have hs : (ι₀ ≫ H) ≫ twistedArrowSource C = twistedArrowSource K ≫ Z := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, e, prod.lift_fst]
  have ht : (ι₀ ≫ H) ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, e, prod.lift_snd]
  obtain ⟨p, h₀, _⟩ := (existsUnique_comparisonPreimage_iff_cutCompatible hs ht).2
    (cutCompatible_iff_cutNormalized.mpr h.2.2)
  refine ⟨p, ?_, fun a ↦ ?_⟩
  · rw [h₀]
    exact cylinderPoint hs ht hz he H rfl h.1 hp
  rw [h₀, mappingEndPoint_edgeAt]
  have hi := congrArg (ι₀ ≫ ·) hr
  rw [ι₀_fst_assoc, ← Category.assoc, ← bottomNat, Category.assoc] at hi
  have ha : (twistedIdentities K).app (op ⦋0⦌) a = (Edge.id a).edge := by
    change K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a = _
    rw [← SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]
    rfl
  rw [← ha]
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) a) hi

/-- Removing the terminal parameter recovers the original section. -/
theorem mappingEndDiagram_point {B : SSet.{u}} {X : B ⟶ C} {Y : B ⟶ C.op}
    (t : B ⟶ twistedArrow C) (hx : t ≫ twistedArrowSource C = X)
    (hy : t ≫ twistedArrowTarget C = Y) :
    mappingEndDiagram (mappingEndPoint t hx hy) = t := by
  rw [mappingEndDiagram, mappingEndPoint, Equiv.apply_symm_apply]
  exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)

namespace EndStraightening

variable [C.Quasicategory] (d : EndStraightening Z E)
  (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])

/-- A relative extension for the prescribed section `q` produces a presheaf
cylinder *and* equality of the original identity labels. The stationarity
is on twisted arrows; we do not assume that straightening preserves a
prescribed homotopy strictly. Thus `q` can be the original section
even when the readback of `b` is only homotopic to it. -/
theorem exists_presheaf_cylinder_of_relative_normalization
    (A : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
      (RightTransformations Z E))
    (hA : Nonempty (SSet.Homotopy (mappingHomEquiv A ≫ d.toEnd)
      (rightTransformationsToEnd Z E)))
    (q : Δ[0] ⟶ comparisonEnd Z E)
    (hq : Nonempty (SSet.Homotopy (mappingHomEquiv b ≫ d.toEnd) q))
    (hr : ExtendsCutNormalizations (identityIndex K) (mappingEndDiagram q)) :
    ∃ (p : Δ[0] ⟶ RightTransformations Z E)
      (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf (Δ[0] ⊗ Δ[1])),
      h.reparameterize SSet.ι₀ = A.reparameterize p ∧ h.reparameterize SSet.ι₁ = b ∧
      ∀ a, MappingEnd.edgeAt (p ≫ rightTransformationsToEnd Z E) (Edge.id a).edge =
        MappingEnd.edgeAt q (Edge.id a).edge := by
  obtain ⟨t, hz, he, ht⟩ := pointLift q
  rw [← ht, mappingEndDiagram_point] at hr
  obtain ⟨_, h, hi⟩ := exists_stationary_normalization t hr
  obtain ⟨p, hp, ha⟩ := exists_strict_identity_lift t hz he h hi
  rw [ht] at hp
  let : (comparisonEnd Z E).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_twistedArrowProjection C) _
  have hpb := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
    (((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hp).trans
      ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hq).symm)
  obtain ⟨H, h₀, h₁⟩ := (d.hits_iff_presheaf_cylinder A hA p b).1 hpb
  refine ⟨p, H, h₀, h₁, fun a ↦ ?_⟩
  rw [ha, ← ht, mappingEndPoint_edgeAt]

end EndStraightening

namespace ProductAdjointFamily

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
  (x : C _⦋0⦌) (c : CartesianProductInterchange mul)

local notation "R" => F.exponential x
local notation "L" => oppositeExponential (F.exponential x)
local notation "D" => (L ≫ R)

variable (d : EndStraightening (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x))

/-- All data, including the representative and comparison cylinder, are
constructed before the remaining relative problems are posed. Only the
positive simplices of one section occur in the hypothesis. Choose `q = s`
to retain the original descended labels, or `q = mappingHomEquiv b ≫ d.toEnd`
to retain the literal labels of the straightened representative. -/
theorem exists_symmetricUnit_relative_problem :
    ∃ (s : Δ[0] ⟶ comparisonEnd (𝟙 C) D)
      (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])
      (A : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
        (RightTransformations (𝟙 C) D)),
      (∀ a, F.SymmetricUnitTriangles x c a (MappingEnd.edgeAt s (Edge.id a).edge)) ∧
      (∀ a, F.SymmetricUnitTriangles x c a (d.identityLabel b a)) ∧
      Nonempty (SSet.Homotopy (mappingHomEquiv b ≫ d.toEnd) s) ∧
      Nonempty (SSet.Homotopy (mappingHomEquiv A ≫ d.toEnd)
        (rightTransformationsToEnd (𝟙 C) D)) ∧
      ∀ q : Δ[0] ⟶ comparisonEnd (𝟙 C) D,
        Nonempty (SSet.Homotopy (mappingHomEquiv b ≫ d.toEnd) q) →
        (∀ (n : ℕ) (i : Δ[n+1] ⟶ C), ExtendsCutNormalizations (boundary (n+1)).ι
          (tw i ≫ mappingEndDiagram q)) →
        ∃ (p : Δ[0] ⟶ RightTransformations (𝟙 C) D)
          (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
            (Δ[0] ⊗ Δ[1])),
          let η := unitOfRightTransformation p
          h.reparameterize SSet.ι₀ = A.reparameterize p ∧ h.reparameterize SSet.ι₁ = b ∧
          IsQuasicategoryLeftAdjoint L R ∧ η.IsUnit ∧
          (∀ a, F.SymmetricUnitTriangles x c a (η.component a).edge) ∧
          ∀ a, (η.component a).edge = MappingEnd.edgeAt q (Edge.id a).edge := by
  obtain ⟨s, b, J, j₀, j₁, hs, hb⟩ := F.exists_symmetricUnitPresheaf x c d
  have hbs := (d.toEnd_homotopy_iff b s).2 ⟨J, j₀, j₁⟩
  obtain ⟨A, H, h₀, h₁⟩ := d.exists_comparison_cylinder
  have hA := (d.toEnd_homotopy_iff A _).2 ⟨H, h₀, h₁⟩
  refine ⟨s, b, A, hs, hb, hbs, hA, fun q hq he ↦ ?_⟩
  obtain ⟨p, h, e₀, e₁, ha⟩ := d.exists_presheaf_cylinder_of_relative_normalization b A hA q hq
    (extendsCutNormalizations_of_boundary_succ he (identityIndex C))
  obtain ⟨hl, hu, ht⟩ := F.symmetricUnit_of_presheaf_cylinder x c d b hb p A hA h e₀ e₁
  refine ⟨p, h, e₀, e₁, hl, hu, ht, fun a ↦ ?_⟩
  rw [unitOfRightTransformation_component, ha]

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
