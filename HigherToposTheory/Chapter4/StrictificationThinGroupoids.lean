module

public import HigherToposTheory.Chapter4.StrictificationReedyCompletion
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid

/-!
# Strictification for thin ordinary groupoids

A thin groupoid embeds fully faithfully into its discrete category of
components. The ordinary Kan extension along that embedding allows one
factorization per component, with the original maps recovered on restriction.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory.OriginalOrdinaryStrictModelComparison HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe u v w

/-- In a discrete category every arrow is an identity up to equality of its
vertices, so the Reedy degree relation is empty. -/
def ReedyCategory.ofIsDiscrete (J : Type u) [SmallCategory J] [IsDiscrete J] : ReedyCategory J where
  left := ⊤
  right := isomorphisms J
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom f := ⟨IsDiscrete.eq_of_hom f, Subsingleton.elim _ _⟩
  wellFounded_step := ⟨fun x ↦ Acc.intro x (fun y h ↦ by
    rcases reedyStep_iff.mp h with ⟨hne, ⟨f, _⟩ | ⟨f, _⟩⟩
    · exact (hne (IsDiscrete.eq_of_hom f)).elim
    · exact (hne (IsDiscrete.eq_of_hom f).symm).elim)⟩

/-- Both distinguished classes of a discrete category have trivial
endomorphisms. -/
theorem ReedyCategory.ofIsDiscrete_hasTrivialEndomorphisms (J : Type u) [SmallCategory J]
    [IsDiscrete J] : (ofIsDiscrete J).HasTrivialEndomorphisms where
  left_eq_id _ _ := Subsingleton.elim _ _
  right_eq_id _ _ := Subsingleton.elim _ _

private theorem nonempty_hom_of_groupoid_zigzag {I : Type u} [SmallGroupoid I] {x y : I}
    (h : Zigzag x y) : Nonempty (x ⟶ y) := by
  induction h with
  | refl => exact ⟨𝟙 _⟩
  | tail _ h ih =>
    obtain ⟨a⟩ := ih
    rcases h with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
    · exact ⟨a ≫ b⟩
    · exact ⟨a ≫ Groupoid.inv b⟩

/-- In a thin groupoid, a pair of objects in the same component has exactly
one map between them. -/
noncomputable def thinGroupoidComponentsFullyFaithful (I : Type u) [SmallGroupoid I]
    (hI : Quiver.IsThin I) :
    (ConnectedComponents.functorToDiscrete (ConnectedComponents I) (id : _ → _)).FullyFaithful where
  preimage h := (nonempty_hom_of_groupoid_zigzag (Quotient.exact (Discrete.eq_of_hom h))).some
  map_preimage _ := Subsingleton.elim _ _
  preimage_map {x y} _ := (hI x y).elim _ _

/-- A groupoid admitting a faithful functor into a Reedy category is thin.
Together with `thinGroupoidComponentsFullyFaithful`, this identifies the
groupoid indices covered by faithful Reedy embeddings. -/
theorem isThin_groupoid_of_faithful_into_reedy {I J : Type u} [SmallGroupoid I]
    [SmallCategory J] (L : I ⥤ J) [L.Faithful] (R : ReedyCategory J) : Quiver.IsThin I := by
  intro x y
  refine ⟨fun f g ↦ ?_⟩
  have h : L.map (f ≫ inv g) = 𝟙 (L.obj x) := by
    obtain ⟨e, he⟩ := R.iso_eqToHom (L.map (f ≫ inv g))
    have heq : e = rfl := Subsingleton.elim _ _
    rw [he, heq, eqToHom_refl]
  have hfg : f ≫ inv g = 𝟙 x := L.map_injective (h.trans (L.map_id x).symm)
  rw [← cancel_mono (inv g), hfg, IsIso.hom_inv_id]

namespace OriginalOrdinaryStrictification

/-- A thin groupoid admits strictification of the actual weighted diagram in
its original simplicial model category. -/
theorem exists_strict_of_thin_groupoid {I : Type u} [SmallGroupoid I] (hI : Quiver.IsThin I)
    {A : Type v} [Category.{w} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    (f : (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (Q : I ⥤ A) (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j)),
      AreHomotopic f (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let L := ConnectedComponents.functorToDiscrete (ConnectedComponents I) id
  let : L.Full := (thinGroupoidComponentsFullyFaithful I hI).full
  let : L.Faithful := (thinGroupoidComponentsFullyFaithful I hI).faithful
  exact exists_strict_of_fully_faithful_reedy L (ReedyCategory.ofIsDiscrete_hasTrivialEndomorphisms _)
    hA f

end OriginalOrdinaryStrictification

end HigherToposTheory
