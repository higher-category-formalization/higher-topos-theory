module

public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Closure under κ-small colimits

The smallest collection of vertices of a quasicategory which contains a given collection
and is stable under `κ`-small colimits, and its full subcategory.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ColimitCompletion

noncomputable section

section Closure

variable {X : SSet.{v}} (κ : Cardinal.{u})

/-- A collection of vertices is stable under `κ`-small colimits in `X`. -/
def IsStableUnderKappaSmallColimits (Q : X _⦋0⦌ → Prop) : Prop :=
  ∀ ⦃K : SSet.{v}⦄, IsKappaSmall K κ → ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c →
    (∀ k : K _⦋0⦌, Q ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
      Q (colimitConeApex c)

/-- The smallest collection of vertices containing `P₀` and stable under `κ`-small colimits. -/
def kappaColimitClosure (P₀ : X _⦋0⦌ → Prop) (x : X _⦋0⦌) : Prop :=
  ∀ Q : X _⦋0⦌ → Prop, (∀ y, P₀ y → Q y) → IsStableUnderKappaSmallColimits κ Q → Q x

variable {κ}

theorem le_kappaColimitClosure {P₀ : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : P₀ x) :
    kappaColimitClosure κ P₀ x :=
  fun _ h _ ↦ h x hx

theorem isStableUnderKappaSmallColimits_kappaColimitClosure (P₀ : X _⦋0⦌ → Prop) :
    IsStableUnderKappaSmallColimits κ (kappaColimitClosure κ P₀) :=
  fun _ hK c hc hk Q hQ hstab ↦ hstab hK c hc fun k ↦ hk k Q hQ hstab

theorem kappaColimitClosure_minimal {P₀ Q : X _⦋0⦌ → Prop} (hQ : ∀ y, P₀ y → Q y)
    (hstab : IsStableUnderKappaSmallColimits κ Q) {x : X _⦋0⦌}
    (hx : kappaColimitClosure κ P₀ x) : Q x :=
  hx Q hQ hstab

/-- The full subcategory spanned by a collection of vertices. -/
abbrev vertexSubcategory (Q : X _⦋0⦌ → Prop) : X.Subcomplex :=
  fullSubcategory X fun z ↦ Q (HomotopyCategory.objEquiv z)

theorem mem_vertexSubcategory_obj_zero (Q : X _⦋0⦌ → Prop) (x : X _⦋0⦌) :
    x ∈ (vertexSubcategory Q).obj (op ⦋0⦌) ↔ Q x :=
  mem_fullSubcategory_obj_zero _ x

/-- A cone all of whose vertices of the base and whose apex lie in `Q` lifts to the full
subcategory. -/
theorem range_le_vertexSubcategory_of_cone {K : SSet.{v}} {Q : X _⦋0⦌ → Prop}
    (c : simplicialRightCone K ⟶ X)
    (hk : ∀ k : K _⦋0⦌, Q ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
    (ha : Q (colimitConeApex c)) : Subcomplex.range c ≤ vertexSubcategory Q := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  rcases simplicialJoin_vertex_mem_range K Δ[0] x with ⟨k, rfl⟩ | ⟨y, rfl⟩
  · exact hk k
  · have hy : c.app (op ⦋0⦌) ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) y) = colimitConeApex c :=
      congrArg (fun z ↦ (simplicialJoinInr K Δ[0] ≫ c).app (op ⦋0⦌) z)
        (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)))
    change Q (c.app (op ⦋0⦌) _)
    rw [hy]
    exact ha

variable [X.Quasicategory] {Q : X _⦋0⦌ → Prop}

instance quasicategory_vertexSubcategory (Q : X _⦋0⦌ → Prop) :
    (vertexSubcategory Q : SSet.{v}).Quasicategory :=
  fullSubcategory_quasicategory _

end Closure

section SmallColimits

variable {X : SSet.{u + 1}} [X.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
  (hX : PresheafAmbient.AdmitsSmallColimits.{u} X) {Q : X _⦋0⦌ → Prop}
  (hQ : IsStableUnderKappaSmallColimits κ Q)
include hκ hX hQ

omit [X.Quasicategory] in
/-- A `κ`-small diagram in a full subcategory stable under `κ`-small colimits has a colimit
there, which is also a colimit in `X`. -/
theorem exists_isColimitDiagram_vertexSubcategory {K : SSet.{u + 1}} (hK : IsKappaSmall K κ)
    (p : K ⟶ (vertexSubcategory Q : SSet.{u + 1})) :
    ∃ c : simplicialRightCone K ⟶ (vertexSubcategory Q : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ (vertexSubcategory Q).ι) := by
  have := small_of_isKappaSmall hκ hK
  obtain ⟨c, hbase, hc⟩ := hX (p ≫ (vertexSubcategory Q).ι)
  have hk (k : K _⦋0⦌) : Q ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
    rw [hbase]
    exact (mem_vertexSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).2
  let q : simplicialRightCone K ⟶ (vertexSubcategory Q : SSet.{u + 1}) :=
    Subcomplex.lift c (range_le_vertexSubcategory_of_cone c hk (hQ hK c hc hk))
  have hq : q ≫ (vertexSubcategory Q).ι = c := Subcomplex.lift_ι _ _
  refine ⟨q, ?_, isColimitDiagram_of_fullSubcategory _ q (hq.symm ▸ hc), hq.symm ▸ hc⟩
  rw [← cancel_mono (vertexSubcategory Q).ι, Category.assoc, hq, hbase]

/-- A full subcategory stable under `κ`-small colimits admits `κ`-small colimits. -/
theorem isKappaClosed_vertexSubcategory :
    IsKappaClosed (vertexSubcategory Q : SSet.{u + 1}) κ := by
  refine ⟨inferInstance, hκ, fun {K} hK p ↦ ?_⟩
  obtain ⟨c, hbase, hc, -⟩ := exists_isColimitDiagram_vertexSubcategory hκ hX hQ hK p
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hbase⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- The inclusion of a full subcategory stable under `κ`-small colimits preserves and reflects
`κ`-small colimits. -/
theorem isColimitDiagram_comp_vertexSubcategory_ι_iff {K : SSet.{u + 1}}
    (hK : IsKappaSmall K κ)
    (c : simplicialRightCone K ⟶ (vertexSubcategory Q : SSet.{u + 1})) :
    IsColimitDiagram (c ≫ (vertexSubcategory Q).ι) ↔ IsColimitDiagram c := by
  refine ⟨isColimitDiagram_of_fullSubcategory _ c, fun hc ↦ ?_⟩
  obtain ⟨q, hbase, hq, hq'⟩ := exists_isColimitDiagram_vertexSubcategory hκ hX hQ hK
    (simplicialRightConeDiagram.app K ≫ c)
  exact (isColimitDiagram_iff_of_areHomotopic
    ((areHomotopic_of_isColimitDiagram_same_base hq hc hbase).comp_right _)).1 hq'

end SmallColimits

end

end HigherToposTheory.ColimitCompletion
