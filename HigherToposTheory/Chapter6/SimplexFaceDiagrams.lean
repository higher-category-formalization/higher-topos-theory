module

public import HigherToposTheory.Chapter4.CategoryOfSimplices
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Face diagrams in a category of simplices

A collection of nonempty ordered faces of a standard simplex defines an
ordinary diagram in its category of simplices. If each simplex has a least
label of a face containing its image, the diagram is cofinal.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialObjectRestriction

noncomputable section

private abbrev faceDim {n : ℕ} (D : Finset (Fin (n + 1))) : ℕ := D.card - 1

private def orderedFaceIso {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    (Δ[faceDim D] : SSet.{u}) ≅ stdSimplex.face D :=
  stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy D _
    (monoEquivOfFin D (by
      rw [Fintype.card_coe]
      change D.card = (D.card - 1) + 1
      have := Finset.card_pos.2 hD
      omega)))

private def faceLift {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j) :
    (Δ[faceDim D] : SSet.{u}) ⟶ K :=
  (orderedFaceIso D hD).hom ≫ Subcomplex.homOfLE h ≫ inv (Subcomplex.toRange j)

@[reassoc]
private theorem faceLift_comp {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j) :
    faceLift j D hD h ≫ j = (orderedFaceIso D hD).hom ≫ (stdSimplex.face D).ι := by
  have hι : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    calc
      _ = inv (Subcomplex.toRange j) ≫ Subcomplex.toRange j ≫ (Subcomplex.range j).ι :=
        congrArg (inv (Subcomplex.toRange j) ≫ ·) (Subcomplex.toRange_ι j).symm
      _ = _ := by simp
  rw [faceLift, Category.assoc, Category.assoc, hι]
  simp

private instance mono_faceLift {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j) : Mono (faceLift j D hD h) := by
  unfold faceLift
  infer_instance

private theorem range_faceLift_comp {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j) :
    Subcomplex.range (faceLift j D hD h ≫ j) = stdSimplex.face D := by
  have hr : Subcomplex.range (orderedFaceIso.{u} D hD).hom = ⊤ :=
    Subfunctor.range_eq_top _
  rw [faceLift_comp, Subcomplex.range_comp, hr, Subcomplex.image_top]
  exact Subfunctor.range_ι _

private def simplexToFace {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j)
    (σ : CategoryOfSimplices K) (hσ : Subcomplex.range (σ.simplex ≫ j) ≤ stdSimplex.face D) :
    σ ⟶ CategoryOfSimplices.mk (faceLift j D hD h) :=
  CategoryOfSimplices.homMk
    ((stdSimplex.face D).lift (σ.simplex ≫ j) hσ ≫ (orderedFaceIso D hD).inv)
    (by
      apply (cancel_mono j).1
      rw [Category.assoc, Category.assoc, faceLift_comp, Iso.inv_hom_id_assoc]
      exact Subcomplex.lift_ι _ _)

private theorem simplexToFace_range {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j)
    {σ : CategoryOfSimplices K} (a : σ ⟶ CategoryOfSimplices.mk (faceLift j D hD h)) :
    Subcomplex.range (σ.simplex ≫ j) ≤ stdSimplex.face D := by
  rw [← CategoryOfSimplices.w a, Category.assoc, Subcomplex.range_comp, ←
    range_faceLift_comp j D hD h]
  exact Subcomplex.image_le_range _ _

private theorem simplexToFace_hom_ext {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (h : stdSimplex.face.{u} D ≤ Subcomplex.range j)
    {σ : CategoryOfSimplices K} (a b : σ ⟶ CategoryOfSimplices.mk (faceLift j D hD h)) :
    a = b := by
  apply CategoryOfSimplices.hom_ext
  apply (cancel_mono (faceLift j D hD h)).1
  exact (CategoryOfSimplices.w a).trans (CategoryOfSimplices.w b).symm

/-- A monotone family of faces inside a subobject of a standard simplex
gives the actual corresponding diagram of simplices in the subobject. -/
def simplexFaceDiagram {J : Type u} [Category.{u} J] {n : ℕ} {K : SSet.{u}}
    (j : K ⟶ Δ[n]) [Mono j] (D : J → Finset (Fin (n + 1)))
    (hm : ∀ {x y : J}, (x ⟶ y) → D x ⊆ D y) (hn : ∀ x, (D x).Nonempty)
    (hi : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range j) :
    J ⥤ CategoryOfSimplices K where
  obj x := CategoryOfSimplices.mk (faceLift j (D x) (hn x) (hi x))
  map {x y} xy := simplexToFace j (D y) (hn y) (hi y)
    (CategoryOfSimplices.mk (faceLift j (D x) (hn x) (hi x)))
    ((range_faceLift_comp j (D x) (hn x) (hi x)).le.trans
      ((stdSimplex.face_le_face_iff _ _).2 (hm xy)))
  map_id x := simplexToFace_hom_ext j (D x) (hn x) (hi x) _ _
  map_comp {_ _ z} _ _ := simplexToFace_hom_ext j (D z) (hn z) (hi z) _ _

/-- The simplex of the face diagram at `x` has dimension `|D x| - 1`. -/
theorem simplexFaceDiagram_obj_dim {J : Type u} [Category.{u} J] {n : ℕ} {K : SSet.{u}}
    (j : K ⟶ Δ[n]) [Mono j] (D : J → Finset (Fin (n + 1)))
    (hm : ∀ {x y : J}, (x ⟶ y) → D x ⊆ D y) (hn : ∀ x, (D x).Nonempty)
    (hi : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range j) (x : J) :
    ((simplexFaceDiagram j D hm hn hi).obj x).dim = (D x).card - 1 := by
  unfold simplexFaceDiagram
  rfl

theorem simplexFaceDiagram_precomp {I J : Type u} [Category.{u} I] [Category.{u} J]
    {n : ℕ} {K : SSet.{u}} (j : K ⟶ Δ[n]) [Mono j]
    (D : J → Finset (Fin (n + 1))) (hm : ∀ {x y : J}, (x ⟶ y) → D x ⊆ D y)
    (hn : ∀ x, (D x).Nonempty)
    (hi : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range j) (F : I ⥤ J) :
    F ⋙ simplexFaceDiagram j D hm hn hi = simplexFaceDiagram j (D ∘ F.obj)
      (fun a ↦ hm (F.map a)) (fun x ↦ hn (F.obj x)) (fun x ↦ hi (F.obj x)) := by
  unfold simplexFaceDiagram
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y a
  exact simplexToFace_hom_ext j (D (F.obj y)) (hn (F.obj y)) (hi (F.obj y)) _ _

theorem simplexFaceDiagram_comp_map {J : Type u} [Category.{u} J]
    {n : ℕ} {K L : SSet.{u}} (j : K ⟶ Δ[n]) (k : L ⟶ Δ[n]) [Mono j] [Mono k]
    (a : K ⟶ L) (ha : a ≫ k = j) (D : J → Finset (Fin (n + 1)))
    (hm : ∀ {x y : J}, (x ⟶ y) → D x ⊆ D y) (hn : ∀ x, (D x).Nonempty)
    (hi : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range j)
    (hi' : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range k) :
    simplexFaceDiagram j D hm hn hi ⋙ CategoryOfSimplices.map a =
      simplexFaceDiagram k D hm hn hi' := by
  have hFace (x : J) : faceLift j (D x) (hn x) (hi x) ≫ a = faceLift k (D x) (hn x) (hi' x) := by
    apply (cancel_mono k).1
    rw [Category.assoc, ha, faceLift_comp, faceLift_comp]
  have ho (x : J) : ((simplexFaceDiagram j D hm hn hi ⋙ CategoryOfSimplices.map a).obj x) =
      (simplexFaceDiagram k D hm hn hi').obj x :=
    congrArg (fun s : (Δ[faceDim (D x)] : SSet.{u}) ⟶ L ↦ CategoryOfSimplices.mk s) (hFace x)
  refine CategoryTheory.Functor.ext ho ?_
  intro x y f
  let b := ((simplexFaceDiagram j D hm hn hi ⋙ CategoryOfSimplices.map a).obj y).simplex
  have hMono : Mono b := by
    change Mono (faceLift j (D y) (hn y) (hi y) ≫ a)
    rw [hFace y]
    infer_instance
  apply CategoryOfSimplices.hom_ext
  apply (cancel_mono b).1
  exact (CategoryOfSimplices.w _).trans (CategoryOfSimplices.w _).symm

/-- The nerve of a face diagram is cofinal if every simplex has a least
label among the faces that contain its image. -/
theorem isCofinal_simplexFaceDiagram {J : Type u} [Category.{u} J] [Quiver.IsThin J]
    {n : ℕ} {K : SSet.{u}}
    (j : K ⟶ Δ[n]) [Mono j] (D : J → Finset (Fin (n + 1)))
    (hm : ∀ {x y : J}, (x ⟶ y) → D x ⊆ D y) (hn : ∀ x, (D x).Nonempty)
    (hi : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range j)
    (hLeast : ∀ σ : CategoryOfSimplices K, ∃ t : J,
      Subcomplex.range (σ.simplex ≫ j) ≤ stdSimplex.face (D t) ∧
      ∀ v : J, Subcomplex.range (σ.simplex ≫ j) ≤ stdSimplex.face (D v) → Nonempty (t ⟶ v)) :
    IsCofinal (nerveMap (simplexFaceDiagram j D hm hn hi)) := by
  classical
  let G := simplexFaceDiagram j D hm hn hi
  apply (isCofinal_nerveMap_iff G).2
  intro σ
  obtain ⟨x, hx, hLeast⟩ := hLeast σ
  let a : StructuredArrow σ G :=
    StructuredArrow.mk (simplexToFace j (D x) (hn x) (hi x) σ hx)
  have hInitial : IsInitial a := by
    refine IsInitial.ofUniqueHom (fun v ↦ StructuredArrow.homMk
      (hLeast v.right (simplexToFace_range j (D v.right) (hn v.right) (hi v.right) v.hom)).some ?_) ?_
    · exact simplexToFace_hom_ext j (D _) (hn _) (hi _) _ _
    · intro v f
      apply StructuredArrow.hom_ext
      exact Subsingleton.elim _ _
  exact isWeaklyContractible_nerve_of_isInitial hInitial

/-- A terminal label selecting the whole ambient simplex also makes the
face diagram cofinal. It selects the terminal object in every comma category. -/
theorem isCofinal_simplexFaceDiagram_of_whole {J : Type u} [Category.{u} J] [Quiver.IsThin J]
    {n : ℕ} (D : J → Finset (Fin (n + 1)))
    (hm : ∀ {x y : J}, (x ⟶ y) → D x ⊆ D y) (hn : ∀ x, (D x).Nonempty)
    (hi : ∀ x, stdSimplex.face.{u} (D x) ≤ Subcomplex.range (𝟙 Δ[n]))
    (x : J) (hx : IsTerminal x) (hD : D x = Finset.univ) :
    IsCofinal (nerveMap (simplexFaceDiagram (𝟙 Δ[n]) D hm hn hi)) := by
  let G := simplexFaceDiagram (𝟙 Δ[n]) D hm hn hi
  apply (isCofinal_nerveMap_iff G).2
  intro σ
  have hTop : Subcomplex.range (σ.simplex ≫ 𝟙 Δ[n]) ≤ stdSimplex.face (D x) := by
    rw [hD, stdSimplex.face_univ]
    exact le_top
  let a : StructuredArrow σ G :=
    StructuredArrow.mk (simplexToFace (𝟙 Δ[n]) (D x) (hn x) (hi x) σ hTop)
  have hTerminal : IsTerminal a := by
    refine IsTerminal.ofUniqueHom (fun v ↦ StructuredArrow.homMk (hx.from v.right) ?_) ?_
    · exact simplexToFace_hom_ext (𝟙 Δ[n]) (D _) (hn _) (hi _) _ _
    · intro v f
      apply StructuredArrow.hom_ext
      exact Subsingleton.elim _ _
  exact isWeaklyContractible_nerve_of_isTerminal hTerminal

end

end HigherToposTheory.SimplicialObjectRestriction
