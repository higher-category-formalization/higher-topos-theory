module

public import HigherToposTheory.Chapter5.KanProductPointSlice
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.CechMonomorphism
public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
public import HigherToposTheory.Chapter7.SpacesArrowsOverEdge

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
set_option backward.isDefEq.respectTransparency false

variable {I : Type u}

/-- The identity edge of the strict Kan product, regarded as a vertex of the
point slice and then transported to the overcategory of the factor vertices. -/
def kanProductIdentityVertex (A : I → KanCat.{u}) :
    (simplicialOvercategory (kanProductPointDiagram A)) _⦋0⦌ :=
  (kanProductPointSliceIso A).hom.app (op ⦋0⦌)
    (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A))))

private theorem nervePointSliceArrowVertex_eq_overcategoryVertex {Z X : KanCat.{u}}
    (f : Z ⟶ X) :
    (@nervePointSliceArrowVertex.{u + 1, u} KanCat.{u} _ _ Z X f) =
      overcategoryVertex (spacesEdgeOfHom f) := by
  apply (simplicialOvercategoryVertexEquiv
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶
      (SimplicialNerve KanCat.{u} : SSet.{u + 1}))).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  exact nervePointSliceArrowVertex_vertexEquiv f

/-- The apex of the identity cone is the actual strict Kan product. -/
theorem kanProductIdentityVertex_apex (A : I → KanCat.{u}) :
    (simplicialOvercategoryProjection (kanProductPointDiagram A)).app (op ⦋0⦌)
      (kanProductIdentityVertex A) = spaces.ofKan (KanCat.product A) := by
  simp only [kanProductIdentityVertex]
  rw [kanProductPointSliceIso_hom_app A 0]
  calc
    (simplicialOvercategoryProjection (kanProductPointDiagram A)).app (op ⦋0⦌)
        ((kanProductPointSliceComparison A).app (op ⦋0⦌)
          (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A))))) =
        (kanProductPointSliceComparison A ≫
          simplicialOvercategoryProjection (kanProductPointDiagram A)).app (op ⦋0⦌)
          (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A)))) := rfl
    _ = (simplicialOvercategoryProjection
        (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1}
          (KanCat.product A))).app (op ⦋0⦌)
        (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A)))) :=
      congrArg
        (fun F : nervePointSlice.{u + 1, u} (KanCat.product A) ⟶
            (SimplicialNerve KanCat.{u} : SSet.{u + 1}) ↦
          F.app (op ⦋0⦌)
            (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A)))))
        (kanProductPointSliceComparison_projection A)
    _ = spaces.ofKan (KanCat.product A) := by
      exact simplicialOvercategoryProjection_overcategoryVertex
        (spacesEdgeOfHom (𝟙 (KanCat.product A)))

/-- The leg of the identity cone at `i` is the point-slice vertex represented by
the actual projection to `A i`. -/
theorem kanProductIdentityVertex_restriction (A : I → KanCat.{u})
    (i : ULift.{u + 1} I) :
    (kanProductPointSliceRestriction A i).app (op ⦋0⦌)
      (kanProductIdentityVertex A) =
    nervePointSliceArrowVertex (KanCat.productProjection A i.down) := by
  simp only [kanProductIdentityVertex]
  rw [kanProductPointSliceIso_hom_app A 0]
  change (kanProductPointSliceComparison A ≫ kanProductPointSliceRestriction A i).app
      (op ⦋0⦌) (overcategoryVertex (spacesEdgeOfHom (𝟙 (KanCat.product A)))) = _
  rw [kanProductPointSliceComparison_leg A i]
  rw [← nervePointSliceArrowVertex_eq_overcategoryVertex (𝟙 (KanCat.product A)),
    nervePointSlicePostcomp_arrowVertex]
  simp only [Category.id_comp]

/-- The leg of the identity cone at `i` is the edge of the actual projection to
`A i`, regarded as a vertex of its point slice. -/
theorem kanProductIdentityVertex_leg (A : I → KanCat.{u})
    (i : ULift.{u + 1} I) :
    (kanProductPointSliceRestriction A i).app (op ⦋0⦌)
      (kanProductIdentityVertex A) =
    overcategoryVertex (spacesEdgeOfHom (KanCat.productProjection A i.down)) := by
  rw [kanProductIdentityVertex_restriction]
  exact nervePointSliceArrowVertex_eq_overcategoryVertex _

/-- The image of the identity edge is a limit cone of the discrete family of
factor vertices.  Its apex is the actual strict Kan product. -/
theorem isInfinityLimit_kanProductIdentityVertex (A : I → KanCat.{u}) :
    IsInfinityLimit (kanProductPointDiagram A) (kanProductIdentityVertex A) := by
  change IsFinal (simplicialOvercategory (kanProductPointDiagram A)) _
  have h := IsFinal.map_iso
    (isFinal_overcategoryVertex_id (spaces.ofKan (KanCat.product A)))
    (kanProductPointSliceIso A)
  convert h using 1
  simp only [kanProductIdentityVertex, spacesEdgeOfHom_id]
  rfl

end

end HigherToposTheory
