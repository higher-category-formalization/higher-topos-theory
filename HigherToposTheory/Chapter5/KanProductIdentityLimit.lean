module

public import HigherToposTheory.Chapter5.KanProductPointSlice
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# The identity cone of a small product of spaces

The identity edge in the point slice at the strict Kan product is final.  The
point-slice isomorphism therefore carries it to a final vertex of the
overcategory of the discrete family of factor vertices.  This is the limit
cone whose apex is the actual strict product, including the empty family.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

variable {I : Type u}

/-- The identity edge of the strict Kan product, regarded as a vertex of the
point slice and then transported to the overcategory of the factor vertices. -/
def kanProductIdentityVertex (A : I → KanCat.{u}) :
    (simplicialOvercategory (kanProductPointDiagram A)) _⦋0⦌ :=
  (kanProductPointSliceIso A).hom.app (op ⦋0⦌)
    (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A))))

private theorem spacesEdgeOfHom_identity (X : KanCat.{u}) :
    spacesEdgeOfHom (𝟙 X) = Edge.id (spaces.ofKan X) := by
  apply Edge.ext
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
    spaces.{u}.σ 0 (spaces.ofKan X)
  have h₀ : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌)
      (ComposableArrows.mk₀ X) = spaces.ofKan X := spaces.vertexEquiv.injective rfl
  rw [← nerve.σ₀_mk₀_eq, ← h₀]
  exact SSet.σ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _

private theorem overcategoryVertex_identity_final {C : SSet.{u}} [C.Quasicategory]
    (a : C _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id a)) := by
  apply (isTruncatedObject_neg_two_iff_isFinal _).1
  apply (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (Edge.id a)).1
  apply (isTruncatedMorphism_neg_two_iff_isIso _).2
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- The image of the identity edge is a limit cone of the discrete family of
factor vertices.  Its apex is the actual strict Kan product. -/
theorem isInfinityLimit_kanProductIdentityVertex (A : I → KanCat.{u}) :
    IsInfinityLimit (kanProductPointDiagram A) (kanProductIdentityVertex A) := by
  change IsFinal (simplicialOvercategory (kanProductPointDiagram A)) _
  have h := IsFinal.map_iso
    (overcategoryVertex_identity_final (spaces.ofKan (KanCat.product A)))
    (kanProductPointSliceIso A)
  convert h using 1
  simp only [kanProductIdentityVertex, spacesEdgeOfHom_identity]
  rfl

end

end HigherToposTheory
