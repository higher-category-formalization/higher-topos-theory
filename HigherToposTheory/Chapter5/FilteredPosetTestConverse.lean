module

public import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.InfinityColimits

/-!
# The converse of the filtered poset test

[HTT Remark 5.3.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)
(April 2017, printed p. 383). A cofinal map of shapes induces a categorical
equivalence between the Book undercategories of a diagram and its restriction.
Thus a cone on the restriction supplies a vertex of the original undercategory.
Given a cofinal nerve of a `κ`-small poset for every `κ`-small simplicial shape,
it suffices to test for cones on `κ`-small poset nerves. The approximation of
shapes in HTT Variants 4.2.3.15 and 4.2.3.16 is an explicit hypothesis here.

All simplicial sets and the posets are small in the same universe. The regular
cardinal can lie in a separate universe.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A categorical equivalence preserves and reflects the existence of a vertex. -/
theorem SimplicialMap.IsCategoricalEquivalence.nonempty_vertices_iff
    {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalEquivalence f) :
    Nonempty (X _⦋0⦌) ↔ Nonempty (Y _⦋0⦌) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨f.app _ x⟩
  · rintro ⟨y⟩
    let := hf.isEquivalence_mapHomotopyCategory
    obtain ⟨x, _⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory f)
      (SSet.HomotopyCategory.mk y)
    induction x using SSet.HomotopyCategory.rec with
    | mk x => exact ⟨x⟩

/-- A cofinal change of shape preserves and reflects nonemptiness of the
actual Book undercategory. -/
theorem IsCofinal.nonempty_simplicialUndercategory_iff
    {K L C : SSet.{u}} [C.Quasicategory] {i : L ⟶ K} (hi : IsCofinal i) (p : K ⟶ C) :
    Nonempty ((simplicialUndercategory p) _⦋0⦌) ↔
      Nonempty ((simplicialUndercategory (i ≫ p)) _⦋0⦌) :=
  (hi.isCategoricalEquivalence_simplicialUndercategoryRestrict p).nonempty_vertices_iff

/-- HTT Remark 5.3.1.12, converse. Given cofinal approximations of all small
shapes by small poset nerves, the extension test on those nerves suffices for
Book `κ`-filteredness. -/
theorem isKappaFiltered_of_poset_cone_extension {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hposet : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
      ∃ (A : Type u) (_ : PartialOrder A), HasCardinalLT A κ ∧
        ∃ i : nerve A ⟶ K, IsCofinal i)
    (hextend : ∀ (A : Type u) [PartialOrder A], HasCardinalLT A κ → ∀ q : nerve A ⟶ C,
      ∃ g : simplicialRightCone (nerve A) ⟶ C, simplicialRightConeDiagram.app (nerve A) ≫ g = q) :
    IsKappaFiltered C κ := by
  refine (isKappaFiltered_iff_nonempty_simplicialUndercategory C hκ).2 ?_
  intro K hK p
  obtain ⟨A, hAOrder, hA, i, hi⟩ := hposet hK
  let _ : PartialOrder A := hAOrder
  obtain ⟨g, hg⟩ := hextend A hA (i ≫ p)
  exact (hi.nonempty_simplicialUndercategory_iff p).2
    ⟨(simplicialUndercategoryVertexEquiv (i ≫ p)).symm ⟨g, hg⟩⟩

end HigherToposTheory
