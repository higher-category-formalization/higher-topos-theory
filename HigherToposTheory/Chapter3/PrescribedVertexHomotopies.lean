module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Changing the values of a functor on vertices

Let `f : S ⟶ Q` be a map from a simplicial set to a quasicategory, and choose for every vertex `x`
of `S` a vertex `y x` of `Q` that is equivalent to `f x`. Then `f` is homotopic to a map with the
values `y x` (`exists_areHomotopic_of_vertices`). The chosen equivalences are a homotopy on the
discrete simplicial set of the vertices of `S`, and a homotopy extends along the monomorphism from
this simplicial set to `S`.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable (S : SSet.{u})

/-- The discrete simplicial set of the vertices of `S`. -/
private def vertexSet : SSet.{u} where
  obj _ := S _⦋0⦌
  map _ := 𝟙 _

private def vertexSetInclusion : vertexSet S ⟶ S where
  app d := ↾fun x ↦ S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro (x : S _⦋0⦌)
    change S.map _ x = S.map f (S.map _ x)
    rw [← Functor.map_comp_apply]
    rfl

private instance : Mono (vertexSetInclusion S) := by
  have (d : SimplexCategoryᵒᵖ) : Mono ((vertexSetInclusion S).app d) := by
    rw [mono_iff_injective]
    intro (x : S _⦋0⦌) (y : S _⦋0⦌) h
    have h' := congrArg (S.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) h
    change S.map _ (S.map _ x) = S.map _ (S.map _ y) at h'
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at h'
    have hid : (SimplexCategory.const d.unop ⦋0⦌ 0).op ≫ (SimplexCategory.const ⦋0⦌ d.unop 0).op =
        𝟙 (op ⦋0⦌) := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rwa [hid, Functor.map_id_apply, Functor.map_id_apply] at h'
  exact NatTrans.mono_of_mono_app _

private theorem vertexSetInclusion_app_zero (x : S _⦋0⦌) :
    (vertexSetInclusion S).app (op ⦋0⦌) x = x := by
  change S.map _ x = x
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

variable {S}

/-- A map to a quasicategory is homotopic to one with prescribed equivalent values on vertices. -/
theorem exists_areHomotopic_of_vertices {Q : SSet.{u}} [Q.Quasicategory] (f : S ⟶ Q)
    (y : S _⦋0⦌ → Q _⦋0⦌)
    (h : ∀ x, Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (y x))) :
    ∃ g : S ⟶ Q, AreHomotopic f g ∧ ∀ x, g.app (op ⦋0⦌) x = y x := by
  let J := SSet.coherentIso.{u}
  have h' (x : S _⦋0⦌) := exists_coherentIso_of_isomorphic_vertices (h x).some
  choose k hk₀ hk₁ using h'
  let H : vertexSet S ⊗ J ⟶ Q :=
    { app d := ↾fun z ↦ (k z.1).app d z.2
      naturality d e a := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, j⟩
        exact ConcreteCategory.congr_hom ((k x).naturality a) j }
  have hend (t : J _⦋0⦌) (d : SimplexCategoryᵒᵖ) (x : S _⦋0⦌) :
      (lift (𝟙 (vertexSet S)) (SSet.const t) ≫ H).app d x =
        Q.map (SimplexCategory.const d.unop ⦋0⦌ 0).op ((k x).app (op ⦋0⦌) t) :=
    ConcreteCategory.congr_hom ((k x).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) t
  have h₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = vertexSetInclusion S ≫ f := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro (x : S _⦋0⦌)
    refine (hend _ d x).trans ?_
    rw [hk₀]
    exact (ConcreteCategory.congr_hom
      (f.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) x).symm
  obtain ⟨K, hK, hKH⟩ := exists_coherentCylinder_extension_of_mono (vertexSetInclusion S) f H h₀
  let : J.KanComplex := coherentIso_kanComplex
  refine ⟨lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ K,
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨K, hK, rfl⟩, fun x ↦ ?_⟩
  have h₁ : vertexSetInclusion S ≫ lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ K =
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H := by
    rw [← hKH, ← Category.assoc, ← Category.assoc]
    congr 1
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x
  change (lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ K).app (op ⦋0⦌)
    ((vertexSetInclusion S).app (op ⦋0⦌) x) = _ at h₂
  rw [vertexSetInclusion_app_zero] at h₂
  refine h₂.trans ((hend _ _ x).trans ?_)
  rw [hk₁]
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (y x) = y x
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

end

end HigherToposTheory
