module

import all HigherToposTheory.Chapter1.SimplicialOvercategories
import all LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import all HigherToposTheory.Chapter5.TruncatedObjects

/-! Exact simplex coordinates for the marked undercategory. In degree one
the coordinate is the prescribed coherent triangle, and in degree two it
is the tetrahedron that verifies composition in the actual slice. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {A : SSet.{u}} (z : A _⦋0⦌)

private abbrev pointUnder := simplicialUndercategory (SSet.const (X := Δ[0]) z)

private abbrev head (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ (Δ[n + 1] : SSet.{u}) :=
  simplicialJoinInl _ (Δ[n] : SSet.{u}) ≫ (prefixPointJoinStdIso.{u} n).hom

/-- Keep the whole simplex over the first vertex, with its literal fixed
initial vertex. -/
def markedSliceSimplexChart (n : ℕ) :
    (pointUnder z) _⦋n⦌ ≃
      { T : (Δ[n + 1] : SSet.{u}) ⟶ A // head n ≫ T = SSet.const z } := by
  let e := prefixPointJoinStdIso.{u} n
  let p : (Δ[0] : SSet.{u}) ⟶ A := SSet.const z
  refine SSet.yonedaEquiv.symm.trans ((simplicialUndercategoryHomEquiv p _).trans ?_)
  refine (Iso.homCongr e (Iso.refl A)).subtypeEquiv fun f => ?_
  change simplicialJoinInl _ _ ≫ f = p ↔
    (simplicialJoinInl _ _ ≫ e.hom) ≫ (e.inv ≫ f ≫ 𝟙 _) = p
  simp only [Category.assoc, Category.comp_id, Iso.hom_inv_id_assoc]

private theorem markedSliceSimplexChart_val (n : ℕ) (x : (pointUnder z) _⦋n⦌) :
    (markedSliceSimplexChart z n x).val =
      (prefixPointJoinStdIso.{u} n).inv ≫
        (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[n]
          (SSet.yonedaEquiv.symm x)).val := by
  change ((prefixPointJoinStdIso.{u} n).inv ≫ _ ≫ 𝟙 A) = _
  rw [Category.comp_id]

/-- A face in the marked slice is the face with the same free vertex
omitted, with its index shifted by the fixed initial mark. -/
theorem markedSliceSimplexChart_face {n : ℕ} (i : Fin (n + 2))
    (x : (pointUnder z) _⦋n + 1⦌) :
    (markedSliceSimplexChart z n ((pointUnder z).δ i x)).val =
      stdSimplex.δ i.succ ≫ (markedSliceSimplexChart z (n + 1) x).val := by
  let p : (Δ[0] : SSet.{u}) ⟶ A := SSet.const z
  let e := prefixPointJoinStdIso.{u} n
  let e' := prefixPointJoinStdIso.{u} (n + 1)
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i)
  have hi : e.inv ≫ j = stdSimplex.δ i.succ ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, prefixPointJoinStdIso_map_delta, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hx : SSet.yonedaEquiv.symm ((pointUnder z).δ i x) =
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  rw [markedSliceSimplexChart_val, markedSliceSimplexChart_val, hx,
    simplicialUndercategoryHomEquiv_naturality]
  change e.inv ≫ j ≫ (simplicialUndercategoryHomEquiv p _ (SSet.yonedaEquiv.symm x)).val =
    _ ≫ e'.inv ≫ _
  rw [← Category.assoc, hi, Category.assoc]

/-- The tetrahedron checks the composition in the undercategory of the
fixed marked vertex using the very same three slice edges. -/
theorem markedSlice_comp_of_tetrahedron
    {x y w : (pointUnder z) _⦋0⦌} (f : Edge x y) (g : Edge y w) (h : Edge x w)
    (T : (Δ[3] : SSet.{u}) ⟶ A) (hz : head 2 ≫ T = SSet.const z)
    (hf : stdSimplex.δ (3 : Fin 4) ≫ T = (markedSliceSimplexChart z 1 f.edge).val)
    (hg : stdSimplex.δ (1 : Fin 4) ≫ T = (markedSliceSimplexChart z 1 g.edge).val)
    (hh : stdSimplex.δ (2 : Fin 4) ≫ T = (markedSliceSimplexChart z 1 h.edge).val) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = HomotopyCategory.homMk h := by
  let t := (markedSliceSimplexChart z 2).symm ⟨T, hz⟩
  have ht : (markedSliceSimplexChart z 2 t).val = T :=
    congrArg Subtype.val (Equiv.apply_symm_apply (markedSliceSimplexChart z 2) _)
  have face (i : Fin 3) (e : (pointUnder z) _⦋1⦌)
      (he : stdSimplex.δ i.succ ≫ T = (markedSliceSimplexChart z 1 e).val) :
      (pointUnder z).δ i t = e := by
    apply (markedSliceSimplexChart z 1).injective
    apply Subtype.ext
    rw [markedSliceSimplexChart_face, ht]
    exact he
  exact HomotopyCategory.homMk_comp_homMk
    (show Edge.CompStruct f g h from ⟨t, face 2 _ hf, face 0 _ hg, face 1 _ hh⟩)

private theorem head_face_three : head.{u} 1 ≫ stdSimplex.δ (3 : Fin 4) = head.{u} 2 := by
  change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫
    (prefixPointJoinStdIso 1).hom) ≫ stdSimplex.δ (3 : Fin 4) =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[2] ≫
        (prefixPointJoinStdIso 2).hom
  rw [prefixPointJoinStdIso_point, prefixPointJoinStdIso_point]
  change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫
    SSet.stdSimplex.map (SimplexCategory.δ (3 : Fin 4)) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
  rw [← Functor.map_comp]
  congr 1

/-- A filler of the given boundary verifies composition of its literal
slice faces. Its fixed vertex follows from the first of those faces. -/
theorem markedSlice_comp_of_filled_boundary
    {x y w : (pointUnder z) _⦋0⦌} (f : Edge x y) (g : Edge y w) (h : Edge x w)
    (B : (∂Δ[3] : SSet.{u}) ⟶ A)
    (hf : boundary.ι (3 : Fin 4) ≫ B = (markedSliceSimplexChart z 1 f.edge).val)
    (hg : boundary.ι (1 : Fin 4) ≫ B = (markedSliceSimplexChart z 1 g.edge).val)
    (hh : boundary.ι (2 : Fin 4) ≫ B = (markedSliceSimplexChart z 1 h.edge).val)
    (T : (Δ[3] : SSet.{u}) ⟶ A) (hT : (boundary 3).ι ≫ T = B) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = HomotopyCategory.homMk h := by
  have face (i : Fin 4) : stdSimplex.δ i ≫ T = boundary.ι i ≫ B := by
    rw [← boundary.ι_ι_assoc, hT]
  have hz : head 2 ≫ T = SSet.const z := by
    rw [← head_face_three, Category.assoc, face 3, hf]
    exact (markedSliceSimplexChart z 1 f.edge).property
  exact markedSlice_comp_of_tetrahedron z f g h T hz
    ((face 3).trans hf) ((face 1).trans hg) ((face 2).trans hh)

/-- Glue the four specified triangle maps, preserving every face as a map
of simplicial sets. -/
theorem exists_marked_tetrahedron_boundary (faces : Fin 4 → ((Δ[2] : SSet.{u}) ⟶ A))
    (compat : ∀ (i j : Fin 4) (hij : i < j),
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ faces i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ faces j) :
    ∃ B : (∂Δ[3] : SSet.{u}) ⟶ A, ∀ i, boundary.ι i ≫ B = faces i := by
  have cover : ∀ {n : ℕ} (x : (∂Δ[3] : SSet.{u}) _⦋n⦌),
      ∃ i : Fin 4, True ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x => by
    obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.prop
    exact ⟨i, trivial, hi⟩
  let matching i j (_ _ : True) (h : i < j) := compat i j h
  refine ⟨subcomplexDescFaces (boundary 3) (fun _ => True) cover faces matching, fun i => ?_⟩
  exact subcomplexDescFaces_comp _ _ cover faces matching i trivial (boundary.ι i) (boundary.ι_ι i)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
