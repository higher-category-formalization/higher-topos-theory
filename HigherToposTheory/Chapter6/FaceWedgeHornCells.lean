module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# The cellular presentation of the face–edge wedge inside a horn

Pair each missing face containing the outside vertex with the face obtained
by adjoining the omitted vertex. Attach the upper face along the horn opposite
the omitted vertex, in increasing order of the dimension of the lower face.
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialObjectRestriction

noncomputable section

private abbrev otherVertices {n : ℕ} (i r : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.univ.erase i).erase r

private abbrev cellVertices {n : ℕ} (i r : Fin (n + 1)) (T : Finset (Fin (n + 1))) :
    Finset (Fin (n + 1)) :=
  insert i (insert r T)

private abbrev initialWedge {n : ℕ} (i r : Fin (n + 1)) :
    (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face {r}ᶜ ⊔ stdSimplex.face {i, r}

private def cellStage {n : ℕ} (i r : Fin (n + 1))
    (A : Finset (Finset (Fin (n + 1)))) : (Δ[n] : SSet.{u}).Subcomplex :=
  initialWedge i r ⊔ ⨆ T ∈ A, stdSimplex.face (cellVertices i r T)

private theorem initialWedge_le_cellStage {n : ℕ} (i r : Fin (n + 1))
    (A : Finset (Finset (Fin (n + 1)))) :
    initialWedge.{u} i r ≤ cellStage i r A :=
  le_sup_left

private theorem mem_cellStage_iff {n d : ℕ} {i r : Fin (n + 1)}
    {A : Finset (Finset (Fin (n + 1)))} (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    x ∈ (cellStage i r A).obj _ ↔
      (∀ a, x a ≠ r) ∨ (∀ a, x a = i ∨ x a = r) ∨
        ∃ T ∈ A, ∀ a, x a ∈ cellVertices i r T := by
  simp [cellStage, stdSimplex.mem_face_iff, or_assoc]

private def faceEmbedding {n m : ℕ} {D : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o D) :
    (Δ[m] : SSet.{u}) ⟶ Δ[n] :=
  (stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy D m e)).hom ≫
    (stdSimplex.face D).ι

private instance mono_faceEmbedding {n m : ℕ} {D : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o D) : Mono (faceEmbedding.{u} e) := by
  unfold faceEmbedding
  infer_instance

private theorem range_faceEmbedding {n m : ℕ} {D : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o D) :
    Subcomplex.range (faceEmbedding.{u} e) = stdSimplex.face D := by
  let f := (stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy.{u} D m e)).hom
  have hf : Subcomplex.range f = ⊤ := Subfunctor.range_eq_top f
  change Subcomplex.range (f ≫ (stdSimplex.face D).ι) = _
  rw [Subcomplex.range_comp, hf, Subcomplex.image_top]
  exact Subfunctor.range_ι _

private theorem faceEmbedding_app {n m d : ℕ} {D : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o D) (x : (Δ[m] : SSet.{u}) _⦋d⦌) (a : Fin (d + 1)) :
    ((faceEmbedding e).app _ x) a = (e (x a)).val :=
  rfl

private theorem mem_horn_image_iff {n m d : ℕ} {D : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o D) (j : Fin (m + 1)) (x : (Δ[n] : SSet.{u}) _⦋d⦌) :
    x ∈ ((horn m j).image (faceEmbedding e)).obj _ ↔
      (∀ a, x a ∈ D) ∧ ∃ v ∈ D, v ≠ (e j).val ∧ ∀ a, x a ≠ v := by
  rw [Subcomplex.image_obj, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hvj, hv⟩ := (mem_horn_iff_notMem_range y j).1 hy
    refine ⟨fun a ↦ (e (y a)).property, (e v).val, (e v).property, ?_, ?_⟩
    · intro h
      exact hvj (e.injective (Subtype.ext h))
    · intro a h
      exact hv ⟨a, e.injective (Subtype.ext h)⟩
  · rintro ⟨hx, v, hv, hvj, hvx⟩
    let y : (Δ[m] : SSet.{u}) _⦋d⦌ :=
      stdSimplex.objMk
        { toFun := fun a ↦ e.symm ⟨x a, hx a⟩
          monotone' := fun _ _ h ↦ e.symm.monotone (stdSimplex.monotone_apply x h) }
    refine ⟨y, (mem_horn_iff_notMem_range y j).2 ?_, ?_⟩
    · refine ⟨e.symm ⟨v, hv⟩, ?_, ?_⟩
      · intro h
        exact hvj (by simpa using congrArg (fun k ↦ (e k).val) h)
      · rintro ⟨a, h⟩
        have hy : e.symm ⟨x a, hx a⟩ = e.symm ⟨v, hv⟩ := h
        exact hvx a (by simpa using congrArg (fun k ↦ (e k).val) hy)
    · ext a : 1
      rw [faceEmbedding_app]
      change (e (e.symm ⟨x a, hx a⟩)).val = _
      simp

private theorem cellStage_inf_cell {n m : ℕ} {i r : Fin (n + 1)}
    (hir : i ≠ r) {T : Finset (Fin (n + 1))} (hT : T.Nonempty) (hTi : i ∉ T) (hTr : r ∉ T)
    (e : Fin (m + 1) ≃o cellVertices i r T) {j : Fin (m + 1)} (hj : (e j).val = i)
    {A : Finset (Finset (Fin (n + 1)))} (hTA : T ∉ A)
    (hmax : ∀ S ∈ A, S.card ≤ T.card)
    (hfaces : ∀ v ∈ T, (T.erase v).Nonempty → T.erase v ∈ A) :
    cellStage.{u} i r A ⊓ stdSimplex.face (cellVertices i r T) =
      (horn m j).image (faceEmbedding e) := by
  classical
  ext d x
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d
  change x ∈ (cellStage i r A).obj (op ⦋d⦌) ∩
    (stdSimplex.face (cellVertices i r T)).obj (op ⦋d⦌) ↔ _
  rw [Set.mem_inter_iff, mem_cellStage_iff, stdSimplex.mem_face_iff,
    mem_horn_image_iff, hj]
  constructor
  · rintro ⟨hx | hx | ⟨S, hSA, hx⟩, hCell⟩
    · exact ⟨hCell, r, by simp, hir.symm, hx⟩
    · obtain ⟨v, hv⟩ := hT
      exact ⟨hCell, v, by simp [hv], fun h ↦ hTi (h ▸ hv), fun a h ↦
        (hx a).elim (fun ha ↦ hTi ((h.symm.trans ha) ▸ hv))
          (fun ha ↦ hTr ((h.symm.trans ha) ▸ hv))⟩
    · have hn : ¬ T ⊆ S := by
        intro h
        exact hTA ((Finset.eq_of_subset_of_card_le h (hmax S hSA)).symm ▸ hSA)
      obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.1 hn
      have hvi : v ≠ i := fun h ↦ hTi (h ▸ hvT)
      have hvr : v ≠ r := fun h ↦ hTr (h ▸ hvT)
      refine ⟨hCell, v, by simp [hvT], hvi, fun a h ↦ ?_⟩
      exact hvS (by simpa [h, hvi, hvr] using hx a)
  · rintro ⟨hCell, v, hv, hvi, hmiss⟩
    refine ⟨?_, hCell⟩
    by_cases hvr : v = r
    · exact Or.inl (hvr ▸ hmiss)
    have hvT : v ∈ T := by simpa [hvi, hvr] using hv
    have hx : ∀ a, x a ∈ cellVertices i r (T.erase v) := by
      intro a
      simpa [Finset.mem_insert, Finset.mem_erase, hmiss a] using hCell a
    by_cases hempty : (T.erase v).Nonempty
    · exact Or.inr (Or.inr ⟨_, hfaces v hvT hempty, hx⟩)
    · right
      left
      intro a
      simpa [Finset.not_nonempty_iff_eq_empty.mp hempty] using hx a

private theorem cellStage_insert {n : ℕ} (i r : Fin (n + 1))
    (A : Finset (Finset (Fin (n + 1)))) (T : Finset (Fin (n + 1))) :
    cellStage.{u} i r (insert T A) = cellStage i r A ⊔ stdSimplex.face (cellVertices i r T) := by
  classical
  ext d x
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d
  change x ∈ (cellStage i r (insert T A)).obj (op ⦋d⦌) ↔
    x ∈ (cellStage i r A).obj (op ⦋d⦌) ∪
      (stdSimplex.face (cellVertices i r T)).obj (op ⦋d⦌)
  rw [Set.mem_union, mem_cellStage_iff, mem_cellStage_iff, stdSimplex.mem_face_iff]
  simp only [Finset.mem_insert]
  aesop

private theorem homOfLE_cellStage_insert {n m : ℕ} {i r : Fin (n + 1)}
    (hir : i ≠ r) {T : Finset (Fin (n + 1))} (hT : T.Nonempty) (hTi : i ∉ T) (hTr : r ∉ T)
    (e : Fin (m + 1) ≃o cellVertices i r T) {j : Fin (m + 1)} (hj : (e j).val = i)
    {A : Finset (Finset (Fin (n + 1)))} (hTA : T ∉ A)
    (hmax : ∀ S ∈ A, S.card ≤ T.card)
    (hfaces : ∀ v ∈ T, (T.erase v).Nonempty → T.erase v ∈ A)
    (W : MorphismProperty SSet.{u}) [W.IsStableUnderCobaseChange]
    (hW : W (horn m j).ι) :
    W (Subcomplex.homOfLE (S₁ := cellStage i r A) (S₂ := cellStage i r (insert T A))
      (by rw [cellStage_insert]; exact le_sup_left)) := by
  classical
  let f := faceEmbedding.{u} e
  let B := cellStage.{u} i r A
  let P := cellStage.{u} i r (insert T A)
  let H := horn.{u} m j
  have hInf : B ⊓ Subcomplex.range f = Subcomplex.range (H.ι ≫ f) := by
    rw [range_faceEmbedding, ← Subcomplex.image_eq_range]
    exact cellStage_inf_cell hir hT hTi hTr e hj hTA hmax hfaces
  have hSup : Subcomplex.range f ⊔ Subcomplex.range B.ι = P := by
    have hB : Subcomplex.range B.ι = B := Subfunctor.range_ι B
    rw [range_faceEmbedding, hB, sup_comm]
    exact (cellStage_insert i r A T).symm
  let g : (H : SSet.{u}) ⟶ B := B.lift (H.ι ≫ f) (hInf ▸ inf_le_left)
  have sq : CommSq H.ι g f B.ι := ⟨rfl⟩
  have hInf' : Subcomplex.range f ⊓ Subcomplex.range B.ι = Subcomplex.range (H.ι ≫ f) := by
    have hB : Subcomplex.range B.ι = B := Subfunctor.range_ι B
    rwa [hB, inf_comm]
  have po := Subcomplex.isPushout_of_range_sup_inf sq hSup hInf'
  have hEq : P.lift B.ι (hSup ▸ le_sup_right) =
      Subcomplex.homOfLE (S₁ := B) (S₂ := P)
        (by
          change cellStage i r A ≤ cellStage i r (insert T A)
          rw [cellStage_insert]
          exact le_sup_left) := by
    rfl
  rw [← hEq]
  exact W.of_isPushout po.flip hW

private theorem cellStage_mem {n : ℕ} {i r : Fin (n + 1)}
    (hir : i ≠ r) (W : MorphismProperty SSet.{u}) [W.ContainsIdentities] [W.RespectsIso]
    [W.IsStableUnderComposition] [W.IsStableUnderCobaseChange]
    (hW : ∀ m, 2 ≤ m → m < n → ∀ j, W (horn m j).ι)
    (A : Finset (Finset (Fin (n + 1))))
    (hA : ∀ T ∈ A, T.Nonempty ∧ T ⊂ otherVertices i r)
    (hdown : ∀ T ∈ A, ∀ S ⊂ T, S.Nonempty → S ∈ A) :
    W (Subcomplex.homOfLE (initialWedge_le_cellStage i r A)) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hempty : A.Nonempty
    · obtain ⟨T, hTA, hmax⟩ := Finset.exists_max_image A Finset.card hempty
      obtain ⟨hT, hproper⟩ := hA T hTA
      let B := A.erase T
      have hdownB : ∀ S ∈ B, ∀ V ⊂ S, V.Nonempty → V ∈ B := by
        intro S hSB V hv hV
        obtain ⟨_, hSA⟩ := Finset.mem_erase.mp hSB
        refine Finset.mem_erase.2 ⟨?_, hdown S hSA V hv hV⟩
        intro h
        exact (not_lt_of_ge (hmax S hSA)) (h ▸ Finset.card_lt_card hv)
      have hprevious := ih B (Finset.erase_ssubset hTA)
        (fun S hSB ↦ hA S (Finset.mem_erase.mp hSB).2) hdownB
      have hfaces : ∀ v ∈ T, (T.erase v).Nonempty → T.erase v ∈ B := by
        intro v hv hV
        have hlt := Finset.erase_ssubset hv
        exact Finset.mem_erase.2 ⟨hlt.ne, hdown T hTA _ hlt hV⟩
      have hTi : i ∉ T := fun h ↦ by simpa using (hproper.subset h)
      have hTr : r ∉ T := fun h ↦ by simpa using (hproper.subset h)
      have hOther : (otherVertices i r).card = n - 1 := by
        have hr : r ∈ Finset.univ.erase i := by simp [hir.symm]
        rw [otherVertices, Finset.card_erase_of_mem hr,
          Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
      have hd : T.card + 1 < n := by
        have hc := Finset.card_lt_card hproper
        omega
      have hd' : 2 ≤ T.card + 1 := by
        have := Finset.card_pos.2 hT
        omega
      have hCard : (cellVertices i r T).card = (T.card + 1) + 1 := by
        simp [cellVertices, hir, hTi, hTr, Finset.card_insert_of_notMem]
      let e : Fin ((T.card + 1) + 1) ≃o cellVertices i r T :=
        monoEquivOfFin (cellVertices i r T) ((Fintype.card_coe _).trans hCard)
      let j := e.symm ⟨i, by simp⟩
      have hj : (e j).val = i := by simp [j]
      have hlast := homOfLE_cellStage_insert hir hT hTi hTr e hj (Finset.notMem_erase T A)
        (fun S hSB ↦ hmax S (Finset.mem_erase.mp hSB).2) hfaces W (hW _ hd' hd j)
      let P (L : (Δ[n] : SSet.{u}).Subcomplex) :=
        ∃ hL : initialWedge.{u} i r ≤ L, W (Subcomplex.homOfLE hL)
      have hcomp : P (cellStage i r (insert T B)) :=
        ⟨initialWedge_le_cellStage i r (insert T B), W.comp_mem _ _ hprevious hlast⟩
      have hstep : cellStage.{u} i r (insert T B) = cellStage i r A :=
        congrArg (cellStage i r) (Finset.insert_erase hTA)
      exact (Eq.mp (congrArg P hstep) hcomp).choose_spec
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hempty
      subst A
      have hStage : cellStage.{u} i r ∅ = initialWedge i r := by simp [cellStage]
      have hIso : IsIso (Subcomplex.homOfLE (initialWedge_le_cellStage i r ∅)) :=
        inferInstanceAs (IsIso (Subcomplex.eqToIso hStage.symm).hom)
      exact W.of_isIso _

private abbrev allCells {n : ℕ} (i r : Fin (n + 1)) : Finset (Finset (Fin (n + 1))) :=
  (otherVertices i r).ssubsets.erase ∅

private theorem mem_allCells {n : ℕ} {i r : Fin (n + 1)} {T : Finset (Fin (n + 1))} :
    T ∈ allCells i r ↔ T.Nonempty ∧ T ⊂ otherVertices i r := by
  classical
  rw [allCells, Finset.mem_erase, Finset.mem_ssubsets, Finset.nonempty_iff_ne_empty]

private theorem cellStage_allCells_eq_horn {n : ℕ} (i r : Fin (n + 3)) (hir : i ≠ r) :
    cellStage.{u} i r (allCells i r) = horn (n + 2) i := by
  classical
  ext d x
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d
  rw [mem_cellStage_iff, mem_horn_iff_notMem_range]
  constructor
  · rintro (hx | hx | ⟨T, hT, hx⟩)
    · exact ⟨r, hir.symm, fun ⟨a, h⟩ ↦ hx a h⟩
    · obtain ⟨v, hvi, hvr⟩ := Fin.exists_ne_and_ne_of_two_lt i r (by omega)
      exact ⟨v, hvi, fun ⟨a, h⟩ ↦ (hx a).elim
        (fun ha ↦ hvi (h.symm.trans ha)) (fun ha ↦ hvr (h.symm.trans ha))⟩
    · have hproper := (mem_allCells.1 hT).2
      have hn : ¬ otherVertices i r ⊆ T := fun h ↦ hproper.not_ge h
      obtain ⟨v, hv, hvT⟩ := Finset.not_subset.1 hn
      have hv' : v ≠ r ∧ v ≠ i := by simpa [otherVertices] using hv
      refine ⟨v, hv'.2, fun ⟨a, h⟩ ↦ hvT ?_⟩
      simpa [h, hv'.1, hv'.2] using hx a
  · rintro ⟨v, hvi, hvx⟩
    by_cases hvr : v = r
    · subst v
      exact Or.inl (fun a h ↦ hvx ⟨a, h⟩)
    have hv : v ∈ otherVertices i r := by simp [otherVertices, hvi, hvr]
    let T := (otherVertices i r).erase v
    have hT : T ⊂ otherVertices i r := Finset.erase_ssubset hv
    have hx : ∀ a, x a ∈ cellVertices i r T := by
      intro a
      have ha : x a ≠ v := fun h ↦ hvx ⟨a, h⟩
      by_cases hxi : x a = i
      · simp [hxi]
      by_cases hxr : x a = r
      · simp [hxr]
      simp [T, otherVertices, ha, hxi, hxr]
    by_cases he : T.Nonempty
    · exact Or.inr (Or.inr ⟨T, mem_allCells.2 ⟨he, hT⟩, hx⟩)
    · exact Or.inr (Or.inl (fun a ↦ by
        simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hx a))

/-- The inclusion of the face opposite `r` and the edge on `i,r` into the
horn opposite `i` belongs to every class stable under pushouts and composition
that contains the horns of dimensions between two and `n + 1`. -/
theorem faceWedge_compl_edge_to_horn_mem {n : ℕ} (i r : Fin (n + 3)) (hir : i ≠ r)
    (W : MorphismProperty SSet.{u}) [W.ContainsIdentities] [W.RespectsIso]
    [W.IsStableUnderComposition] [W.IsStableUnderCobaseChange]
    (hW : ∀ m, 2 ≤ m → m < n + 2 → ∀ j, W (horn m j).ι)
    (h : stdSimplex.face.{u} {r}ᶜ ⊔ stdSimplex.face {i, r} ≤ horn (n + 2) i) :
    W (Subcomplex.homOfLE h) := by
  have hp : ∀ T ∈ allCells i r, T.Nonempty ∧ T ⊂ otherVertices i r :=
    fun _ hT ↦ mem_allCells.1 hT
  have hd : ∀ T ∈ allCells i r, ∀ S ⊂ T, S.Nonempty → S ∈ allCells i r :=
    fun T hT S hST hS ↦ mem_allCells.2 ⟨hS, hST.trans (hp T hT).2⟩
  have hcell := cellStage_mem hir W hW (allCells i r) hp hd
  let P (B : (Δ[n + 2] : SSet.{u}).Subcomplex) :=
    ∃ hB : initialWedge.{u} i r ≤ B, W (Subcomplex.homOfLE hB)
  have hs : P (cellStage i r (allCells i r)) := ⟨_, hcell⟩
  obtain ⟨_, hHorn⟩ := Eq.mp (congrArg P (cellStage_allCells_eq_horn i r hir)) hs
  exact hHorn

end

end HigherToposTheory.SimplicialObjectRestriction
